{

open Ast
open Util
open Lexing
open Parser

(* set file name *)
let set_file_name lexbuf name =
  lexbuf.lex_curr_p <- { lexbuf.lex_curr_p with pos_fname = name }

let lexical_error lexbuf msg =
  let pos = lexeme_start_p lexbuf in
  let loc = Loc.make pos pos in
  Error.syntax_error loc msg

(* A tuple index or a version number. *)
let small_int lexbuf num =
  match int_of_string_opt num with
  | Some n -> n
  | None -> lexical_error lexbuf ("The number " ^ num ^ " is too large here")

(* The bit-vector literal [value]bv[width]: a positive width, and a value below 2^width. *)
let bitvec_literal lexbuf value width =
  let error msg =
    Error.syntax_error (Loc.make (lexeme_start_p lexbuf) (lexeme_end_p lexbuf)) msg
  in
  let width = small_int lexbuf width in
  let value = Z.of_string value in
  if width < 1 then error "The width of a bit vector is a positive integer"
  else if Z.(geq value (shift_left one width)) then
    error (Printf.sprintf "The value %s does not fit in %d bits" (Z.to_string value) width)
  else Expr.BitVecLit (value, width)

(* The exact value of the decimal whole.fraction. *)
let decimal whole fraction =
  Q.make (Z.of_string (whole ^ fraction)) Z.(pow (of_int 10) (String.length fraction))

(* --- Automatic semicolon insertion ---

   A semicolon is only ever meaningful in two places in the grammar: terminating a statement in
   the body of a proc/lemma, and (optionally) separating the case branches of a data type
   declaration. Everywhere else -- a callable's requires/ensures/invariant clauses, a module or
   callable header split across lines, a sequence of include directives, the members of a module
   body -- consecutive entries are separated by nothing but whitespace, with no semicolon wanted
   or tolerated. This means a newline only ever needs to be considered for insertion while lexing
   inside a statement list; everywhere else it is unconditionally just whitespace, regardless of
   what precedes or follows it. [lex_state] is threaded functionally through every call below (no
   mutable state) and tracks exactly this:

   - [scopes] is a stack (innermost first) of the kind of each currently-open parenthesis,
     bracket, pipe-bracket, ghost-brace, or plain-brace group:
       - [Group], for a parenthesis/bracket/pipe-bracket group, a func/pred/invariant body, or a
         data type's variant list (the latter two only because they may contain further nested
         groups, e.g. a quantifier trigger, that must also suppress insertion; the body/variant
         list's own separators need no help from insertion, since the grammar already allows
         nothing between consecutive entries there).
       - [Loop_header], for a while loop's condition parenthesis, and afterwards for the (possibly
         empty) span of invariant clauses that follows it up to the loop's body: this is not a
         group, but it isn't a statement list either, since it isn't preceded by any body-opening
         keyword to classify a brace by -- the loop's body brace is only recognized as such when
         it directly follows a complete-looking token (see [next_brace_kinds] below), as opposed to
         a quantifier trigger nested inside an invariant's expression, which never is.
       - [Literal], for the braces of a set literal or comprehension, which open where an
         expression must follow (see [opens_literal]); their closing brace ends an expression.
       - [Module_list], for a module body: nothing (semicolon or otherwise) separates its members.
       - [Stmt_list], for a proc/lemma body or a nested block/loop body: the only scope in which a
         newline, or the brace closing it, may produce a semicolon.
       - [Match_arms], for the arms of a `match` statement: as a [Group], except that a brace
         in it opens an arm's block.
     The stack starts empty, which behaves like [Group] (or, equivalently, like top level before
     any module has been entered) for insertion purposes: never insert.
   - [last_token_can_end_stmt] records whether the most recently lexed token could plausibly be
     the last token of a complete statement or expression (an identifier, literal, a closing
     paren or bracket, or a bare `return`) as opposed to one that necessarily expects more to
     follow (an infix operator, a keyword like if, a comma, etc). Insertion only happens when this
     is true; it also disambiguates a loop's body brace (preceded by such a token) from a trigger
     nested in an invariant (preceded by :: or a previous trigger's closing brace, neither of
     which qualifies).
   - [next_brace_kinds] classifies pending plain braces: [Group] for func/pred/inv or data,
     [Module_list] for modules, and [Stmt_list] for proc/lemma/axiom. A match or data expression
     temporarily overrides a pending callable body; [brace_kind_restorations] restores that
     classification when the expression's brace closes. Otherwise the current scope determines
     the kind (covering nested blocks and triggers).
   - [next_paren_is_loop_cond] records whether the next '(' lexed opens a while loop's condition
     (set right after seeing [WHILE], consumed by that very next '(').
   - [next_lt_opens_atomic_token]/[in_atomic_token_brackets] track the same way, for
     [AtomicToken<P>]'s '<'/'>' pair -- the one place these lex as a closing delimiter rather
     than the comparison operator LT/GT ordinarily do, so a statement ending in [AtomicToken<P>]
     can have [last_token_can_end_stmt] set on its '>' the same as a closing paren/bracket would.

   Two cases need a token of lookahead: a leading ':' may continue a multi-line ternary
   rather than begin a new statement, and 'atomic' before 'proc' is a declaration
   modifier rather than the start of a contract or block. [on_newline] and [make_token]
   share the token buffer for these decisions. *)

type scope_kind = Group | Literal | Loop_header | Match_arms | Module_list | Stmt_list | Trigger

type lex_state = {
  scopes : scope_kind list;
  (* Expected closers keep adjacent grouping punctuation outside a literal. *)
  enumeration_closers : string list;
  last_token_can_end_stmt : bool;
  next_brace_kinds : scope_kind list;
  brace_kind_restorations : (int * scope_kind list) list;
  next_paren_is_loop_cond : bool;
  (* Same lookahead-free trick as [next_paren_is_loop_cond]/[Loop_header]: [AtomicToken<P>]
     (parser.mly's [ATOMICTOKEN LT qid = qual_ident GT]) is the only place '<'/'>' are a
     closing delimiter pair rather than the comparison operator LT/GT ordinarily lex as.
     [next_lt_opens_atomic_token] is set on [ATOMICTOKEN], consumed by the very next [LT];
     [in_atomic_token_brackets] is set by that [LT], consumed by the matching [GT]. Without
     this, a statement ending in [AtomicToken<P>] (e.g. a bare `var tok: AtomicToken<P>`
     declaration) never got its semicolon inserted, since a trailing '>' otherwise always
     looks like an unfinished comparison awaiting its right operand. *)
  next_lt_opens_atomic_token : bool;
  in_atomic_token_brackets : bool;
  (* Set on [OPENS], consumed by the very next token: the braces of an empty `opens {}`
     clause are a [Group], and must not claim the classification [next_brace_kinds]
     holds for the callable's body. *)
  next_brace_is_opens : bool;
  (* Set on the tokens a trigger's braces follow -- [COLONCOLON], [ENSURES], and the closing
     brace of a previous trigger -- and consumed by the next token. A trigger's braces are a
     [Trigger] scope, and like those of `opens {}` leave [next_brace_kinds] to the body. *)
  next_brace_is_trigger : bool;
  (* Set on [WITH] in a callable's header, and consumed by the next token: the braces of a
     proof in a contract clause are a [Stmt_list], which suspends [next_brace_kinds] until
     they close. *)
  next_brace_is_proof : bool;
  (* Set on a quantifier and consumed by its [COLONCOLON], which a trigger may follow,
     unlike the `::` of a comprehension or a list. *)
  in_quantifier_vars : bool;
  (* Whether the last token may be followed by a block, which a brace then opens even
     though the token cannot end a statement (see [opens_literal]). *)
  last_token_precedes_block : bool;
  (* `return` may be followed directly by a compound literal. *)
  last_token_is_return : bool;
  (* What follows `is` names a constructor, which may be an operator like `::`. *)
  last_token_is_is : bool;
}

let initial_state =
  { scopes = [];
    enumeration_closers = [];
    last_token_can_end_stmt = false;
    next_brace_kinds = [];
    brace_kind_restorations = [];
    next_paren_is_loop_cond = false;
    next_lt_opens_atomic_token = false;
    in_atomic_token_brackets = false;
    next_brace_is_opens = false;
    next_brace_is_trigger = false;
    next_brace_is_proof = false;
    in_quantifier_vars = false;
    last_token_precedes_block = false;
    last_token_is_return = false;
    last_token_is_is = false;
  }

(* Whether a plain brace opens an enumeration literal: it does where an expression must
   follow, i.e. after a token that can neither end a statement nor, in a statement list,
   precede a block. *)
let opens_literal st =
  let precedes_block =
    st.last_token_precedes_block
    && (match st.scopes with Stmt_list :: _ | Module_list :: _ | [] -> true | _ -> false)
  in
  let opens_arm_block = match st.scopes with Match_arms :: _ -> true | _ -> false in
  not (st.next_brace_is_opens || st.next_brace_is_trigger || st.next_brace_is_proof
       || st.last_token_can_end_stmt
       || precedes_block || opens_arm_block)

(* Computes the state to carry forward after producing [tok], given the state [st] beforehand. *)
let advance st (tok : Parser.token) =
  let enumeration_closers =
    match tok, st.enumeration_closers with
    | ENUM_OPEN opener, _ -> Expr.enumeration_closer opener :: st.enumeration_closers
    | LBRACEPIPE, _ -> "}" :: st.enumeration_closers
    | LBRACKETPIPE, _ -> "]" :: st.enumeration_closers
    | (ENUM_CLOSE _ | RBRACEPIPE | RBRACKETPIPE), _ :: rest -> rest
    | _ -> st.enumeration_closers
  in
  let scopes =
    match tok with
    | LPAREN -> (if st.next_paren_is_loop_cond then Loop_header else Group) :: st.scopes
    | LBRACKET | LBRACEPIPE | LBRACKETPIPE | ENUM_OPEN _ -> Group :: st.scopes
    | LENUMBRACE -> Literal :: st.scopes
    | LGHOSTBRACE -> Stmt_list :: st.scopes
    | RPAREN ->
        (match st.scopes with
         (* The loop condition just closed: what follows (invariant clauses, then the body) is
            neither a group nor (yet) a statement list. *)
         | Loop_header :: rest -> Loop_header :: rest
         | _ :: rest -> rest
         | [] -> [])
    | RBRACKET | RBRACEPIPE | RBRACKETPIPE | ENUM_CLOSE _ | RENUMBRACE | RGHOSTBRACE ->
        (match st.scopes with _ :: rest -> rest | [] -> [])
    | LBRACE when st.next_brace_is_opens -> Group :: st.scopes
    | LBRACE when st.next_brace_is_trigger -> Trigger :: st.scopes
    | LBRACE when st.next_brace_is_proof -> Stmt_list :: st.scopes
    | LBRACE ->
        (match st.scopes with
         | Loop_header :: rest
           when st.last_token_can_end_stmt && st.next_brace_kinds = [] ->
             (* A complete-looking token (the last invariant's expression, or the bare condition
                if there are none) just precedes this brace: it's the loop's own body. A trigger
                pattern nested in an invariant's expression is never preceded by such a token (::
                or a previous trigger's closing brace precede it instead), so is not mistaken for
                one here. *)
             Stmt_list :: rest
         | scopes ->
             let kind =
               match st.next_brace_kinds with
               | k :: _ -> k
               | [] ->
                   (match scopes with
                    | (Group | Literal | Loop_header) :: _ -> Group
                    | _ -> Stmt_list)
             in
             kind :: scopes)
    | RBRACE -> (match st.scopes with _ :: rest -> rest | [] -> [])
    | _ -> st.scopes
  in
  let next_brace_kinds =
    match tok with
    (* [MATCH] for the same reason as [DATA]: a `match`'s arm list is a `case` list just
       like a variant list, whose own separators the grammar already tolerates without
       help from insertion. Classifying it matters because [next_brace_kinds] is sticky --
       inside a `proc`, the pending [Stmt_list] set by [PROC] would otherwise be claimed
       by the *match's* brace rather than the body's, turning each arm-ending newline
       into a semicolon and leaving a trailing one before the closing brace. *)
    | FUNC _ -> [Group]
    (* A mask member's definition is a list of entries. As a contextual keyword, `mask` declares
       one only among a module's members. *)
    | MASK when (match st.scopes with Module_list :: _ -> true | _ -> false) -> [Group]
    | DATA -> Group :: st.next_brace_kinds
    (* A `match` that starts a statement is a `match` statement, whose arms are blocks. *)
    | MATCH ->
        let starts_stmt =
          st.last_token_precedes_block
          && (match st.scopes with Stmt_list :: _ -> true | _ -> false)
        in
        (if starts_stmt then Match_arms else Group) :: st.next_brace_kinds
    | MODULE _ -> [Module_list]
    | PROC | LEMMA | AXIOM -> [Stmt_list]
    | LBRACE when st.next_brace_is_opens || st.next_brace_is_trigger -> st.next_brace_kinds
    | LBRACE -> [] (* suspended classifications resume at the closing brace *)
    | RBRACE ->
        (match st.brace_kind_restorations with
         | (depth, kinds) :: _ when depth = List.length st.scopes -> kinds
         | _ -> st.next_brace_kinds)
    | _ -> st.next_brace_kinds
  in
  let brace_kind_restorations =
    match tok, st.brace_kind_restorations with
    | LBRACE, _ when st.next_brace_is_proof ->
        (List.length scopes, st.next_brace_kinds) :: st.brace_kind_restorations
    | LBRACE, _ when not (st.next_brace_is_opens || st.next_brace_is_trigger) ->
        (match st.next_brace_kinds with
         | _ :: (_ :: _ as rest) -> (List.length scopes, rest) :: st.brace_kind_restorations
         | _ -> st.brace_kind_restorations)
    | RBRACE, (depth, _) :: rest when depth = List.length st.scopes -> rest
    | _ -> st.brace_kind_restorations
  in
  let next_brace_is_opens = match tok with OPENS | DEPENDS -> true | _ -> false in
  let next_brace_is_proof =
    match tok with WITH -> not (List.is_empty st.next_brace_kinds) | _ -> false
  in
  let next_brace_is_trigger =
    match tok, st.scopes with
    | COLONCOLON, _ -> st.in_quantifier_vars
    | ENSURES, _ | RBRACE, Trigger :: _ -> true
    | _ -> false
  in
  let in_quantifier_vars =
    match tok with
    | QUANT _ -> true
    | COLONCOLON -> false
    | _ -> st.in_quantifier_vars
  in
  let last_token_precedes_block =
    match tok with
    | ELSE | WITH | ATOMIC | DATA | LBRACE | RBRACE | SEMICOLON | LGHOSTBRACE | RGHOSTBRACE ->
        true
    | _ -> false
  in
  let next_paren_is_loop_cond =
    match tok with
    | WHILE -> true
    | LPAREN -> false (* consumed, whether or not it triggered [Loop_header] above *)
    | _ -> st.next_paren_is_loop_cond
  in
  let next_lt_opens_atomic_token =
    match tok with
    | ATOMICTOKEN -> true
    | LT -> false (* consumed, whether or not it triggered [in_atomic_token_brackets] below *)
    | _ -> st.next_lt_opens_atomic_token
  in
  let in_atomic_token_brackets =
    match tok with
    | LT -> st.next_lt_opens_atomic_token
    | GT -> false (* consumed *)
    | _ -> st.in_atomic_token_brackets
  in
  let last_token_can_end_stmt =
    match tok with
    | IDENT _ | UNDERSCORE | WITHIN | DEPENDS | OPAQUE | REVEAL | MASK | MODIDENT _ | CONSTVAL _ | CONSTTYPE _ | ATOMICTOKEN
    | STRINGVAL _ | HASH _
    | RPAREN | RBRACKET | RBRACEPIPE | RBRACKETPIPE | ENUM_CLOSE _ | RENUMBRACE
    (* Unlike every other keyword here, `return` can legally end a statement
       on its own -- a return with no values, from a callable with no `returns`
       clause. A `return` with values is always followed by at least one more
       token before the next newline, so this can't misfire on those. *)
    | RETURN -> true
    | RBRACE when (match st.scopes with Group :: _ -> true | _ -> false) -> true
    (* The closing '>' of [AtomicToken<P>] -- see [in_atomic_token_brackets]'s doc comment.
       [st], not the freshly-computed [in_atomic_token_brackets] above, since what matters is
       whether *this* '>' was the closing one, i.e. the state as of just before it. *)
    | GT when st.in_atomic_token_brackets -> true
    | _ -> st.last_token_is_is
  in
  { scopes; enumeration_closers; last_token_can_end_stmt; next_brace_kinds; brace_kind_restorations; next_paren_is_loop_cond;
    next_lt_opens_atomic_token; in_atomic_token_brackets; next_brace_is_opens;
    next_brace_is_trigger; next_brace_is_proof; in_quantifier_vars; last_token_precedes_block;
    last_token_is_return = (match tok with RETURN -> true | _ -> false);
    last_token_is_is = (match tok with IS -> true | _ -> false);
    }

(* Produces [tok], pairing it with the state to carry forward after it, and no buffered
   follow-up token (see [on_newline] for the one case that needs one). *)
let emit st (tok : Parser.token) = advance st tok, tok, None

(* Decides, given the state [st] as of just before a newline (i.e. reflecting the last real
   token lexed), whether that newline should be interpreted as a semicolon. Deciding this needs
   one token of lookahead: a next token that can never legally start a statement continues the
   previous line instead -- ':', e.g. in a multi-line ternary split right after '?' and again
   right after ':', where the '?' branch (say, a bare identifier) looks like a complete
   statement in its own right; and 'with' and 'requires', the clauses of an assertion's
   proof. [peek] lexes that one lookahead token; since doing so unavoidably consumes it from the
   buffer, it is threaded back out as a third, optional "replay this token next" component, which
   the ['\n'] rule pairs with the lookahead's own source positions and [make_token] then returns
   verbatim on its following call instead of touching the lexbuf again. *)
let on_newline st ~peek =
  match st.scopes with
  | Stmt_list :: _ when st.last_token_can_end_stmt ->
      let st', tok, _ = peek { st with last_token_can_end_stmt = false } in
      (match tok with
       (* Neither starts a statement: they continue an assertion's proof clauses. *)
       | COLON | WITH | REQUIRES -> Some (st', tok, None)
       | _ ->
           (* The token after the semicolon follows it, as the start of a statement. *)
           let st_semicolon = advance st SEMICOLON in
           Some (st_semicolon, SEMICOLON, Some (advance st_semicolon tok, tok)))
  | _ -> None

(* A brace closing a statement list ends its last statement, as a line break would: the
   semicolon is produced at the brace, which is then replayed. *)
let close_brace st lexbuf (tok : Parser.token) =
  match st.scopes with
  | Stmt_list :: _ when st.last_token_can_end_stmt ->
      let brace_start_p = lexbuf.lex_start_p and brace_curr_p = lexbuf.lex_curr_p in
      let st_semicolon = advance st SEMICOLON in
      lexbuf.lex_curr_p <- brace_start_p;
      ( st_semicolon,
        SEMICOLON,
        Some (advance st_semicolon tok, tok, brace_start_p, brace_curr_p) )
  | _ -> emit st tok

let retreat lexbuf count =
  lexbuf.lex_curr_pos <- lexbuf.lex_curr_pos - count;
  lexbuf.lex_curr_p <-
    { lexbuf.lex_curr_p with pos_cnum = lexbuf.lex_curr_p.pos_cnum - count }

let emit_operator st lexbuf op =
  try emit st (Hashtbl.find Terminals.operator_table op)
  with Not_found ->
    let loc = Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p in
    let ident = Ident.make loc op 0 in
    let last = op.[String.length op - 1] in
    if Char.equal last ':' then emit st (RABINOPSYM ident)
    else
      match op.[0] with
      | '*' | '%' -> emit st (MULTOPSYM ident)
      | '+' | '-' -> emit st (ADDOPSYM ident)
      | '<' | '>' -> emit st (RELOPSYM ident)
      | '=' | '!' -> emit st (EQOPSYM ident)
      | '&' -> emit st (ANDOPSYM ident)
      | '|' -> emit st (OROPSYM ident)
      | _ -> lexical_error lexbuf ("Unknown operator: " ^ op)

}

(* A carriage return is only ever recognized as part of a line terminator, so a
   stray one remains the lexical error it always was. *)
let newline = '\r'? '\n'
(* `,` is deliberately excluded: unlike every character here, it never combines with a
   neighbor to form a longer operator (see Terminals.operator_table), so folding it into
   [operator_char+]'s maximal munch only ever causes harm -- e.g. `AtomicToken<P>,` lexing
   `>,` as one (unregistered, and hence rejected) two-character candidate operator, instead
   of `>` and `,` separately, whenever a `>` or another operator character is immediately
   followed by a comma with no space. Matched as its own single-character alternative below,
   the same way `;` already is, for exactly this reason. *)
let operator_char = ['+''-''*''%''.'':''?''>''<''=''&''|''!']
let operator_start = ['+''-''*''%'':''?''>''<''=''&''|''!']
let operator = '/' | ';' | ',' | operator_start operator_char* | "." | ".."
let digit_char = ['0'-'9']
let ident_char = ['A'-'Z''a'-'z''_']
let lowercase_char = ['a'-'z''_']
let uppercase_char = ['A'-'Z']
let ident = lowercase_char ('\'' | ident_char | digit_char)*
let mod_ident = uppercase_char ('\'' | ident_char | digit_char)*
let digits = digit_char+
let enum_open = ['(' '[' '{' '<']+ '|'
let enum_close = '|' [')' ']' '}' '>']+
(* Consume a punctuation run, then put unused characters back for the next token. *)
let enum_open_run = enum_open operator_char*
let enum_close_run = enum_close operator_char*
let operator_before_enum_open = operator_char+ enum_open_run

rule token_lex st = parse
  [' ' '\t'] { token_lex st lexbuf }
| newline {
    (* Where an inserted semicolon belongs: the line break itself, i.e. just past
       the last token on the line being ended -- the carriage return of a CRLF
       pair, where there is one, being part of that break rather than of the
       line's text. *)
    let nl_pos = lexbuf.lex_start_p in
    Lexing.new_line lexbuf;
    match on_newline st ~peek:(fun st -> token_lex st lexbuf) with
    | Some (st', tok, None) -> st', tok, None
    | Some (st', tok, Some (pending_st, pending_tok)) ->
        (* Deciding to insert consumed the lookahead token, leaving the lexbuf's
           positions describing *it* -- so menhir would give the inserted
           SEMICOLON, and hence the statement it terminates, an end position on
           the next line, past the token that starts the next statement. Report
           the semicolon at the line break instead, and stash the lookahead's own
           positions to be restored when it is replayed. That restore also puts
           [lex_curr_p] back the way [Lexing.engine] left it, before the next
           token is scanned from it. *)
        let pending_start_p = lexbuf.lex_start_p in
        let pending_curr_p = lexbuf.lex_curr_p in
        lexbuf.lex_start_p <- nl_pos;
        lexbuf.lex_curr_p <- nl_pos;
        st', tok, Some (pending_st, pending_tok, pending_start_p, pending_curr_p)
    | None -> token_lex st lexbuf
  }
| "//" [^ '\n' '\r']* { token_lex st lexbuf }
| "/*" { comments 0 st lexbuf }
| "{|" { emit st LBRACEPIPE }
| "[|" { emit st LBRACKETPIPE }
| enum_open_run as spelling {
    let bar = String.index spelling '|' in
    let opener = String.sub spelling 0 bar in
    let first = opener.[0] in
    let split =
      bar > 1 &&
      (match first with
       | '(' -> st.last_token_can_end_stmt && not st.last_token_is_return
       | '[' | '{' -> st.last_token_can_end_stmt && not st.last_token_is_return
       | '<' -> st.last_token_can_end_stmt && not st.last_token_is_return
       | _ -> false)
    in
    if split then begin
      retreat lexbuf (String.length spelling - 1);
      match first with
      | '(' -> emit st LPAREN
      | '[' -> emit st LBRACKET
      | '{' -> emit st LBRACE
      | '<' -> emit_operator st lexbuf "<"
      | _ -> assert false
    end else begin
      retreat lexbuf (String.length spelling - bar - 1);
      emit st (ENUM_OPEN opener)
    end
  }
| enum_close_run as spelling {
    let suffix = String.sub spelling 1 (String.length spelling - 1) in
    match st.enumeration_closers with
    | expected :: _
      when String.length suffix >= String.length expected
           && String.sub suffix 0 (String.length expected) = expected ->
        retreat lexbuf (String.length suffix - String.length expected);
        let tok =
          match expected with
          | "}" -> RBRACEPIPE
          | "]" -> RBRACKETPIPE
          | _ -> ENUM_CLOSE expected
        in
        emit st tok
    | _ when String.for_all (function ')' | ']' | '}' -> false | _ -> true) suffix ->
        let loc = Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p in
        emit st (OROPSYM (Ident.make loc spelling 0))
    | _ -> lexical_error lexbuf "Mismatched enumeration delimiter"
  }
| operator_before_enum_open as spelling {
    let is_opener = function '(' | '[' | '{' | '<' -> true | _ -> false in
    let rec after_opener i =
      if i < String.length spelling && is_opener spelling.[i] then after_opener (i + 1)
      else i
    in
    let rec opener_start i =
      if i >= String.length spelling then
        lexical_error lexbuf "Expected an enumeration opener";
      let after = after_opener i in
      if after > i && after < String.length spelling && spelling.[after] = '|'
      then i
      else opener_start (i + 1)
    in
    let start = opener_start 1 in
    let op = String.sub spelling 0 start in
    retreat lexbuf (String.length spelling - start);
    emit_operator st lexbuf op
  }
| '(' { emit st LPAREN }
| ')' { emit st RPAREN }
| '{' { emit st (if opens_literal st then LENUMBRACE else LBRACE) }
| '}' { close_brace st lexbuf (match st.scopes with Literal :: _ -> RENUMBRACE | _ -> RBRACE) }
| '[' { emit st LBRACKET }
| ']' { emit st RBRACKET }
| "{!" { emit st LGHOSTBRACE }
| "!}" { close_brace st lexbuf RGHOSTBRACE }
| '\\' { emit st BACKSLASH }
| "\"" (( ("\\" _) | [^ '"'] )* as str) "\"" { emit st (STRINGVAL (Scanf.unescaped str)) }
| '!' (ident as word) {
    match Terminals.negated_keyword_prefix word with
    | Some (length, token) ->
        retreat lexbuf (String.length word - length);
        emit st token
    | None ->
        retreat lexbuf (String.length word);
        emit_operator st lexbuf "!"
  }
| operator as op
    {
      (* A user-declarable symbolic operator: not one of the reserved strings in
         [Terminals.operator_table], but still a maximal run of [operator_char]s.
         Classified into a token per Scala's rule (Scala Language Spec SS6.12.3) --
         an operator ending in ':' is right-associative regardless of its leading
         character (matching how `::` itself already behaves); otherwise the
         leading character alone picks the tier, mirroring the tier cascade the
         grammar already has (`*`/`%` -> mult_expr, `+`/`-` -> add_expr, `<`/`>`
         -> the chainable comp_op tier, `=`/`!` -> eq_expr, `&` -> and_expr, `|`
         -> or_expr). A leading `?`/`:' has no tier to classify into (`:` alone
         is only reachable here for a single ':' followed immediately by another
         `operator_char`, since a solitary `:` is itself already reserved) and is
         rejected rather than guessed at. *)
      emit_operator st lexbuf op
  }
| '#' (digit_char+ as num) { emit st (HASH (small_int lexbuf num)) }
| ident as name '^' (digit_char+ as num) { emit st (IDENT(Ident.make (Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p) name (small_int lexbuf num))) }
| mod_ident as kw
    { try
      emit st (Hashtbl.find Terminals.keyword_table kw)
    with Not_found ->
      emit st (MODIDENT (Ident.make (Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p) kw 0))
    }
| ident as kw
    { try
      emit st (Hashtbl.find Terminals.keyword_table kw)
    with Not_found ->
      emit st (IDENT (Ident.make (Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p) kw 0))
    }
| (digits as value) "bv" (digits as width)
    { emit st (CONSTVAL (bitvec_literal lexbuf value width)) }
| digits as num { emit st (CONSTVAL (Expr.Int (Z.of_string num))) }
| (digits as whole) '.' (digits as fraction)
    { emit st (CONSTVAL (Expr.Real (decimal whole fraction))) }
| eof { st, EOF, None }
| _ { lexical_error lexbuf (Printf.sprintf "Unexpected character '%c'" (lexeme_char lexbuf 0)) }

and comments level st = parse
| "*/" { if level = 0 then token_lex st lexbuf
         else comments (level - 1) st lexbuf
       }
| "/*" { comments (level + 1) st lexbuf }
| newline { Lexing.new_line lexbuf; comments level st lexbuf }
| _ { comments level st lexbuf }
| eof { st, EOF, None }

{
(* [make_token ()] returns a fresh, self-contained token supplier of the type menhir expects
   ([Lexing.lexbuf -> Parser.token]), starting from [initial_state]. Calling it again (e.g. for
   the next file) starts over with a fresh state -- there is no global state to reset.

   Buffered tokens retain their lexical state and source positions. Both semicolon
   insertion and declaration-modifier lookahead use this buffer; replaying a token
   restores its own span before it is returned to the parser.

   [warn] receives the deprecated uses of pipes in set and sequence literals.
   [on_token] receives saved spelling when lookahead displaced [Lexing.lexeme],
   or [None] when the caller can still read the current lexeme directly. *)
let make_token ?(on_token = fun _ -> ()) ~warn () =
  let state = ref (initial_state, []) in
  let warn_deprecated lexbuf (tok : Parser.token) =
    let warn_pipes opening closing =
      warn
        (Loc.make lexbuf.lex_start_p lexbuf.lex_curr_p)
        (Printf.sprintf "Deprecated syntax: write %s ... %s instead of %s| ... |%s" opening
           closing opening closing)
    in
    match tok with
    | LBRACEPIPE | ENUM_OPEN "{" -> warn_pipes "{" "}"
    | LBRACKETPIPE | ENUM_OPEN "[" -> warn_pipes "[" "]"
    | _ -> ()
  in
  let take lexbuf =
    match !state with
    | _, (st', tok, start_p, curr_p, text) :: pending ->
        state := (st', pending);
        lexbuf.lex_start_p <- start_p;
        lexbuf.lex_curr_p <- curr_p;
        (tok, Some text)
    | st, [] ->
        let st', tok, pending = token_lex st lexbuf in
        begin match pending with
        | None ->
            state := (st', []);
            (tok, None)
        | Some (next_state, next, start_p, curr_p) ->
            state := (st', [next_state, next, start_p, curr_p, Lexing.lexeme lexbuf]);
            (tok, Some ";")
        end
  in
  fun lexbuf ->
    let tok, text = take lexbuf in
    let tok, text =
      match tok with
      | ATOMIC ->
          let text = Option.value text ~default:(Lexing.lexeme lexbuf) in
          let atomic_state, _ = !state in
          let start_p, curr_p = lexbuf.lex_start_p, lexbuf.lex_curr_p in
          let following, following_text = take lexbuf in
          let following_text = Option.value following_text ~default:(Lexing.lexeme lexbuf) in
          let following_state, pending = !state in
          state :=
            (atomic_state,
             (following_state, following, lexbuf.lex_start_p, lexbuf.lex_curr_p,
              following_text) :: pending);
          lexbuf.lex_start_p <- start_p;
          lexbuf.lex_curr_p <- curr_p;
          ((match following with PROC -> ATOMIC_PROC | _ -> ATOMIC), Some text)
      | _ -> (tok, text)
    in
    on_token text;
    warn_deprecated lexbuf tok;
    tok
}
