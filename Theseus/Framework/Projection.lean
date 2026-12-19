import Theseus.Framework.Reference

/-! Checked access to local binders and subterms of an imported definition.
These queries select existing syntax. At the machine boundary an enclosing
rule must still consume the original block and all of its continuations. -/
namespace Theseus.Framework.Part

abbrev Query := Except (List String)

def require (xs : List α) (context : String) (n : Nat) : Query α :=
  match xs[n]? with
  | some x => .ok x
  | none => .error [context,"missing element",toString n]

def formal (fn : Func) (n : Nat) : Query Param := require fn.params fn.name n

def block (s : Stmt) : Query (List Stmt) :=
  match s with
  | .block ss | .seq [.block ss] => .ok ss
  | _ => .error [statementSite s,"expected a lexical block"]

def statement (s : Stmt) (n : Nat) : Query Stmt :=
  match s with
  | .branch _ a b | .loop _ a b _ => require [a,b] (statementSite s) n
  | _ => do require (← block s) (statementSite s) n

def binding (s : Stmt) : Query (Param × Expr) :=
  match s with
  | .seq [.decl x init] | .decl x init => .ok (x,init)
  | _ => .error [statementSite s,"expected a local initialization"]

def test (s : Stmt) : Query Expr :=
  match s with
  | .branch e .. | .loop e .. => .ok e
  | _ => .error [statementSite s,"expected a conditional or loop test"]

def expression (s : Stmt) : Query Expr :=
  match s with
  | .eval e | .ret (some e) => .ok e
  | _ => .error [statementSite s,"expected a discarded or returned expression"]

def operand (e : Expr) (n : Nat) : Query Expr :=
  let args := match e with
    | .cast _ _ a | .baseCast _ _ a | .unary _ _ _ a | .member _ a _
    | .extended _ a | .cleanup _ a => [a]
    | .binary _ _ a b | .arrayAt _ a b => [a,b]
    | .call _ _ xs | .construct _ _ xs | .specialization _ _ xs
    | .initList _ xs | .aggregate _ _ xs => xs
    | .cond _ a b c => [a,b,c]
    | _ => []
  require args e.info.atLoc n

def descend (e : Expr) (path : List Nat) : Query Expr := path.foldlM operand e

end Theseus.Framework.Part

namespace Theseus.Framework
open Lean Meta Elab Term

/-- Bridge to existing rules taking a line and column relative to their
own source file. The resulting location must still unify with the term
of the imported expression at the application of such a rule. -/
elab "cpp_position% " e:term:arg : term => withTransparency .all do
  let a ← elabTermAndSynthesize e (some (mkConst ``Theseus.Expr))
  let loc ← whnf (← mkAppM ``Info.atLoc #[← mkAppM ``Theseus.Expr.info #[a]])
  let some text := getStringValue? loc | throwErrorAt e "expected a concrete expression location"
  let col :: row :: _ :: _ := (text.splitOn ":").reverse
    | throwErrorAt e "missing line or column in {text}"
  unless col.toNat?.isSome && row.toNat?.isSome do throwErrorAt e "invalid position {text}"
  return mkStrLit (row ++ ":" ++ col)

end Theseus.Framework
