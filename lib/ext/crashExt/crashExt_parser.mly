%{

open Ext.CrashExtInstance

%}

%token CRASH CRASHES RECOVERY DURABLE FROM

%%

%public proc_kind:
| RECOVERY; k = proc_kind { let kind, modifiers = k in (kind, Recovery :: modifiers) }

%public plain_ident:
| RECOVERY { Ident.make (Loc.make $symbolstartpos $endpos) "recovery" 0 }
| DURABLE { Ident.make (Loc.make $symbolstartpos $endpos) "durable" 0 }
| CRASH { Ident.make (Loc.make $symbolstartpos $endpos) "crash" 0 }
| FROM { Ident.make (Loc.make $symbolstartpos $endpos) "from" 0 }

%public field_modifiers:
| DURABLE; m = field_modifiers { let g, ext = m in (g, Durable :: ext) }

%public contract_ext:
| CRASHES; e = expr { Crashes (Stmt.mk_spec e) }
(* An invariant's crash part and its token. *)
| CRASHES; e = expr; WITH; token = expr { CrashPart { part = Stmt.mk_spec e; token } }

(* `crash with { proof }`: ghost code for the next crash point. *)
%public stmt_ext:
| CRASH; WITH; b = block {
    let proof : Stmt.t = { stmt_desc = b; stmt_loc = Loc.make $startpos(b) $endpos(b) } in
    [ Stmt.StmtExt (CrashWith proof) ]
  }
(* `crash from inv(args);`: in a crash proof, the crash part of an invariant. *)
| CRASH; FROM; e = expr; SEMICOLON { [ Stmt.StmtExt (CrashFrom e) ] }
