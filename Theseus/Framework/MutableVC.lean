import Theseus.Framework.MutableLaws
import Lean

/-! Instantiate array formulas only at indices occurring in the current
    verification condition. The resulting implications and congruences
    are proved facts, including when two symbolic indices coincide. -/
namespace Theseus.Framework.Buffer.Mutable

def Each (xs : List Int) (p : Nat → Int → Prop) : Prop :=
  ∀ i, i < xs.length → p i (cell xs i)

def Elements (xs : List Int) (p : Int → Prop) : Prop := ∀ x ∈ xs, p x

variable {xs ys : List Int} {p : Int → Prop}

theorem Elements.atIndex (h : Elements xs p) (i : Nat) :
    i < xs.length → p (cell xs i) := fun ok => h _ (cell_mem ok)

theorem Elements.transport (h : Elements xs p) (perm : ys.Perm xs) : Elements ys p :=
  fun x mem => h x (perm.mem_iff.mp mem)

theorem pairwise {r : Int → Int → Prop}
    (order : ∀ i j, i < xs.length → j < xs.length → i < j → r (cell xs i) (cell xs j)) :
    xs.Pairwise r := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simpa [cell, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using order i j hi hj lt

theorem congrCell (xs : List Int) (i j : Nat) : i = j → cell xs i = cell xs j :=
  congrArg (cell xs)

section
open Lean Meta Elab Tactic

private def piecesAt (ty f : Lean.Expr) : MetaM (Array Lean.Expr) := do
  match ty with
  | .app (.app (.const n _) left) right =>
    if n == ``And then
      let l ← piecesAt left (← mkAppM ``And.left #[f])
      let r ← piecesAt right (← mkAppM ``And.right #[f])
      return l ++ r
    return #[f]
  | _ => return #[f]
termination_by structural ty

private def pieces (f : Lean.Expr) : MetaM (Array Lean.Expr) := do
  piecesAt (← inferType f) f

private def hypotheses : TacticM (Array Lean.Expr) := do
  let mut fs := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then
      fs := fs.push d.toExpr
  return fs

private def expose (facts : Array Lean.Expr) : TacticM Unit := do
  let mut g ← getMainGoal
  for f in facts do
    g := (← g.note (← mkFreshUserName `arrayFact) f).2
  replaceMainGoal [g]

elab "mut_unpack" : tactic => withMainContext do
  let mut facts := #[]
  for f in ← hypotheses do
    if (← inferType f).isAppOf ``And then
      facts := facts ++ (← pieces f)
  expose facts

private def collectCells (e : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let found ← IO.mkRef #[]
  e.forEach fun t => do
    if t.isAppOfArity ``cell 2 && !t.hasLooseBVars then
      found.modify (·.push (t.appFn!.appArg!, t.appArg!))
  found.get

elab "mut_instances" : tactic => withMainContext do
  let fs ← hypotheses
  let mut cells ← collectCells (← getMainTarget)
  let mut points := #[]
  let mut all := #[]
  let mut perms := #[]
  for f in fs do
    let t ← inferType f
    if t.isAppOf ``Each then points := points.push f
    else if t.isAppOf ``Elements then all := all.push f
    else if t.isAppOf ``List.Perm then perms := perms.push f
    else cells := cells ++ (← collectCells t)
  cells := cells.toList.eraseDups.toArray
  let mut facts := #[]
  for f in all do
    for h in perms do
      if ← isDefEq (← inferType f).appFn!.appArg! (← inferType h).appArg! then
        all := all.push (← mkAppM ``Elements.transport #[f,h])
  for (a,i) in cells do
    for h in points do
      if ← isDefEq (← inferType h).appFn!.appArg! a then
        facts := facts.push (mkApp h i)
    for h in all do
      if ← isDefEq (← inferType h).appFn!.appArg! a then
        facts := facts.push (← mkAppM ``Elements.atIndex #[h,i])
  for ((a,i),n) in cells.zipIdx do
    for (b,j) in cells.extract 0 n do
      if ← isDefEq a b then
        facts := facts.push (← mkAppM ``congrCell #[a,i,j])
  expose facts
end

/-- A bound below a prior write uses the original length. Close congruences
between mirrored indices after instantiating the region facts. -/
macro "mut_pointwise" : tactic =>
  `(tactic| focus
    try unfold Each
    intros
    try simp only [List.length_set, List.length_reverse] at *
    all_goals try simp (disch := ((try simp only [List.length_set, List.length_reverse]); omega))
      only [cell_set, cell_reverse, ite_self]
    all_goals (mut_instances; grind only))

end Theseus.Framework.Buffer.Mutable
