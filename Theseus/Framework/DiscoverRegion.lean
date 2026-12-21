import Theseus.Framework.DiscoverPaths

/-! Search for bounds on the not-yet-established part of an extensional
    postcondition. No monotonicity, alias or write value is assumed in the
    proof. Each proposed predicate must be established for every index. -/
namespace Theseus.Framework.Buffer.Discovery
open Linear

/-- The pending interval is [lower, upper). Boundaries are affine forms. -/
structure Interval where
  lower : Form
  upper : Form
  deriving Inhabited

namespace Space

private def possible (s : Space) (domain : List Form) (p : Proposal) (q : Interval) (slack : Int) : Bool := Id.run do
  let init := s.images s.plan.locals
  let some lo := q.lower.subst init | return false
  let some hi := q.upper.subst init | return false
  let facts := domain ++ [(s.axis 0).mul (-1)]
  let small := fun (hs : List Form) (a : Form) => entails hs (a.offset (-slack))
  if !small facts lo || !small facts ((s.axis 0).minus hi) then return false
  let hs := s.natural ++ domain ++ p.invariant
  for region in s.regions s.plan.guard false do
    let exit := region ++ hs
    if !small exit (q.upper.minus q.lower) && !small exit q.upper &&
       !small exit ((s.axis 0).minus q.lower) then return false
  return true

private def intervalText (s : Space) (region : Interval) (points : List String) :
    Except String (List String) := do
  let cols ← s.ids.mapM fun id => s.coordinate id
  let lo := region.lower.showAs cols
  let hi := region.upper.showAs cols
  let rest := "Each s.1 (fun j v => " ++ lo ++ " ≤ (j : Int) → (j : Int) < " ++
    hi ++ " → v = cell xs j)"
  let part := "Each s.1 (fun j v => ((j : Int) < " ++ lo ++ " ∨ " ++ hi ++ " ≤ (j : Int)) → "
  return rest :: points.map (fun pt => part ++ pt ++ " xs key s.1 j v)")

def proposeRegions (s : Space) (domain : List Form) (p : Proposal) (points : List String) :
    Except String (List (List String)) := do
  if points.isEmpty || s.plan.paths.all (·.writes.isEmpty) then return [[]]
  let bounds := (s.activeVars.filter (· ≥ 2)).map s.axis
  let l := s.lit 0
  let h := s.axis 0
  let single := bounds.flatMap (fun x => [Interval.mk x h, Interval.mk l x])
  let paired := bounds.flatMap (fun x => bounds.map (Interval.mk x ·))
  let derived := (s.directions.take 32).flatMap fun x =>
    [Interval.mk x h, Interval.mk l x]
  let shifted := bounds.flatMap fun x => s.constants.flatMap fun c =>
    [Interval.mk (x.offset c) h, Interval.mk l (x.offset c)]
  let mut choices := []
  -- Prefer complete coverage. A bounded uncovered fringe is permissible
  -- only if the original obligations still close at every index, including
  -- those at the fringe. This relaxes the filter, never the proof goal.
  let intervals := single ++ paired ++ shifted ++ derived
  for slack in s.constants.filter (fun k => 0 ≤ k && k ≤ 4) do
    for q in intervals do
      if s.possible domain p q slack then
        let text ← s.intervalText q points
        if !choices.contains text then choices := text :: choices
        if choices.length == 8 then break
    if choices.length == 8 then break
  if choices.isEmpty then throw "no pointwise interval covers both entry and exit within the search budget"
  return choices.reverse

/-- A result-indexed predicate may hold everywhere on exit, and on
    the already covered side of a moving cut during execution. Enumerate
    both orientations from entry coverage, without assuming monotonicity.
    The other argument of the predicate is the actual returned expression. -/
def resultRegions (s : Space) (domain : List Form) (points : List String) :
    Except String (List (List String)) := do
  if points.isEmpty then return [[]]
  let some ret := s.plan.ret | return [[]]
  let value ← s.expression #["s.1"] false ret
  let active ← s.expression #["s.1"] true s.plan.guard
  let init := s.images s.plan.locals
  let facts := (s.axis 0).mul (-1) :: domain
  let liftPoint := fun cut => points.map (fun name =>
    "Each s.1 (fun j v => (" ++ cut ++ " ∨ ¬ " ++ active ++ ") → " ++ name ++
      " xs key " ++ value ++ " j v)")
  let mut candidates := #[]
  let mut cuts := [ret]
  for (id,_) in s.plan.locals do cuts := cuts ++ [.var id]
  for term in cuts.eraseDups do
    let some idx := s.affine term | continue
    let some start := idx.subst init | continue
    let text ← s.expression #["s.1"] true term
    if entails facts start then
      candidates := candidates.push (liftPoint ("(j : Int) < " ++ text))
    if entails facts ((s.axis 0).minus start) then
      candidates := candidates.push (liftPoint (text ++ " ≤ (j : Int)"))
  return candidates.toList ++ [liftPoint "False"]

end Space
end Theseus.Framework.Buffer.Discovery
