%{

open Ext.CrashExtInstance

%}

%token CRASH CRASHES RECOVERY DURABLE FROM LEND REPAY LENDS REPAYS LENT

%%

%public proc_kind:
| RECOVERY; k = proc_kind { let kind, modifiers = k in (kind, Recovery :: modifiers) }

%public plain_ident:
| RECOVERY { Ident.make (Loc.make $symbolstartpos $endpos) "recovery" 0 }
| DURABLE { Ident.make (Loc.make $symbolstartpos $endpos) "durable" 0 }
| CRASH { Ident.make (Loc.make $symbolstartpos $endpos) "crash" 0 }
| FROM { Ident.make (Loc.make $symbolstartpos $endpos) "from" 0 }
| LENT { Ident.make (Loc.make $symbolstartpos $endpos) "lent" 0 }

(* `durable pred p(...)`: a predicate that names only durable state. *)
%public func_decl:
| DURABLE; d = func_decl {
    let decl = d.Callable.call_decl in
    { d with call_decl =
        { decl with call_decl_modifiers = DurablePred :: decl.call_decl_modifiers } }
  }

%public field_modifiers:
| DURABLE; m = field_modifiers { let g, ext = m in (g, Durable :: ext) }

%public contract_ext:
| CRASHES; e = expr { Crashes (Stmt.mk_spec e) }
(* An invariant's crash part, its token, the flag that it is lent, and a proof that the
   body entails it. *)
| CRASHES; e = expr; WITH; token = expr; lent = option(crash_part_lent);
  proof = option(crash_part_proof) {
    CrashPart { part = Stmt.mk_spec e; token; lent; proof }
  }
(* Loans of crash parts that a procedure returns holding, or takes. *)
| LENDS; e = expr { Lends (CrashPoints.loan_ref_of_expr e) }
| REPAYS; e = expr { Repays (CrashPoints.loan_ref_of_expr e) }
(* `crashes with { proof }`: the proof of each crash point that has none of its own. *)
| CRASHES; WITH; b = block {
    CrashProof { stmt_desc = b; stmt_loc = Loc.make $startpos(b) $endpos(b) }
  }

crash_part_lent:
| LENT; e = expr { e }

crash_part_proof:
| WITH; b = block { ({ stmt_desc = b; stmt_loc = Loc.make $startpos(b) $endpos(b) } : Stmt.t) }

(* `crash with { proof }`: ghost code for the next crash point. *)
%public stmt_ext:
| CRASH; WITH; b = block {
    let proof : Stmt.t = { stmt_desc = b; stmt_loc = Loc.make $startpos(b) $endpos(b) } in
    [ Stmt.StmtExt (CrashWith proof) ]
  }
(* `crash from A;`: in a crash proof, the crash parts of the invariants of A. *)
| CRASH; FROM; e = expr; SEMICOLON { [ Stmt.StmtExt (CrashFrom e) ] }
(* `lend inv(args);` and `repay inv(args);`, or `inv(args)[k]` for a part lent by key: lend
   an open invariant's crash part, or take the loan back. *)
| LEND; e = expr; SEMICOLON { [ Stmt.StmtExt (Lend (CrashPoints.loan_ref_of_expr e)) ] }
| REPAY; e = expr; SEMICOLON { [ Stmt.StmtExt (Repay (CrashPoints.loan_ref_of_expr e)) ] }
