import Theseus.Interface.Language

/-! Turn a discovered formula into a rewrite rule. Keep the application
functions and arithmetic the proof author named. Eliminate the learner's
list lookups, measurement projections and Boolean encodings. -/
namespace Theseus.Induction.Learn
open Lean Meta Elab Command

private theorem atomIff (p : Prop) (d : Decidable p) : @decide p d = true ↔ p :=
  @decide_eq_true_iff p d

private theorem baseIff (b : Bool) : b = true ↔ b = true := Iff.rfl

private theorem joinIff {a b : Bool} {p q : Prop} (h : a = true ↔ p) (k : b = true ↔ q) :
    (a && b) = true ↔ p ∧ q := (iff_of_eq (Bool.and_eq_true a b)).trans (and_congr h k)

private theorem lastIff {a : Bool} {p : Prop} (h : a = true ↔ p) :
    (a && true) = true ↔ p := by simpa using h

/-- Expose a selected field definition without normalizing the actual
measurement (which might be a recursive call on a symbolic list). -/
private def expose (body : Expr) : MetaM Expr := do
  transform body (pre := fun e => do
    let e' := e.headBeta
    if e' != e then return .visit e'
    if e.isAppOf ``Measure.read then
      let args := e.getAppArgs
      if args.size ≥ 3 then
        let m ← whnf args[2]!
        if m.isAppOf ``Measure.mk then
          return .visit (m.appArg!.beta (args.extract 3 args.size))
    return .continue)

private def measurement (list : Expr) (i : Nat) (xs : Array Expr) : MetaM Expr := do
  let mut tail := list
  for n in [:i+1] do
    let_expr List.cons _ head rest := ← whnf tail | throwError "missing measurement {i}"
    if n == i then
      let_expr Measure.mk _ _ _ read := ← whnf head | throwError "opaque measurement {i}"
      return ← expose (read.beta xs)
    tail := rest
  throwError "invalid measurement index"

private def comparison (list : Expr) (xs : Array Expr) (a : Atom) : MetaM Expr := do
  let l ← measurement list a.left xs
  let r ← measurement list a.right xs
  let p ← if a.eq then mkEq l r else mkLE l r
  let d ← synthInstance (mkApp (mkConst ``Decidable) p)
  return mkApp2 (mkConst ``atomIff) p d

/-- The kernel checks the proof against the *actual* generated predicate.
No pretty-printed expression or user-provided display label is re-parsed. -/
def exposeFormula (name : Name) (base list : Term) (parts : List Atom) : CommandElabM Json :=
  liftTermElabM do
    let inv := mkConst name
    let fixed ← instantiateMVars (← Term.elabTerm base none)
    let ms ← instantiateMVars (← Term.elabTerm list none)
    let decl := name ++ `spec
    let (type,value) ← forallTelescopeReducing (← inferType inv) fun args _ => do
      unless args.size == 2 do throwError "expected a two-argument invariant"
      let mut tail := none
      for atom in parts.reverse do
        let proof ← comparison ms args atom
        tail ← match tail with
          | none => some <$> mkAppM ``lastIff #[proof]
          | some h => some <$> mkAppM ``joinIff #[proof,h]
      let first := mkApp (mkConst ``baseIff) (mkAppN fixed args)
      let body ← match tail with
        | none => mkAppM ``lastIff #[first]
        | some h => mkAppM ``joinIff #[first,h]
      let goal ← mkEq (mkAppN inv args) (mkConst ``Bool.true)
      let iff := mkApp2 (mkConst ``Iff) goal (← inferType body).appArg!
      return (← mkForallFVars args iff, ← mkLambdaFVars args body)
    let type ← instantiateMVars type
    let value ← instantiateMVars value
    if value.hasMVar || type.hasMVar || value.hasSorry then throwError "incomplete formula proof"
    addDecl (.thmDecl {name := decl, levelParams := [], type, value})
    return Json.mkObj [("name",toJson decl.toString), ("type",toJson (← ppExpr type).pretty)]

end Theseus.Induction.Learn
