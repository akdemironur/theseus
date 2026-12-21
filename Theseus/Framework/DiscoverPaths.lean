import Theseus.Framework.DiscoverRender

/-! Conditional invariants proposed from path preimages. A comparison
    may mark a region of state where an initial equality still holds,
    or where a retained observation from an earlier step is available.
    All selected implications become ordinary proof obligations. -/
namespace Theseus.Framework.Buffer.Discovery.Space
open Mutable.Flow Linear

private def polarity (s : Space) (test : Val × Bool) : Except String String := do
  let t ← s.expression #["s.1"] true test.1
  return if test.2 then t else "(¬ " ++ t ++ ")"

private def fromHead : Val → Bool
  | .read v i => v == 0 && fromHead i
  | .op _ l r => fromHead l && fromHead r
  | _ => true

private def reads : Val → Bool
  | .read .. => true
  | .op _ l r => reads l || reads r
  | _ => false

private def stable (p : Path) : Val → Bool
  | .var id => (p.values.lookup id).all (· == .var id)
  | .lit _ => true
  | .op _ l r => stable p l && stable p r
  | .read v i => v == 0 && p.writes.isEmpty && stable p i

/-- Find incoming edges on which the comparison could hold at the next
    head. Missing arithmetic information preserves the edge. -/
private def preimages (edges : List Edge) (fixed : List Form) (regions : List (List Form)) :
    List (Edge × List Form) :=
  edges.flatMap fun e => regions.filterMap fun test =>
    let hs := fixed ++ e.guards ++ test.filterMap (·.subst e.next)
    if inconsistent hs then none else some (e, hs)

private def equal (hs : List Form) (x : Form) :=
  entails hs x && entails hs (x.mul (-1))

def implications (s : Space) (domain : List Form) (p : Proposal) :
    Except String (List String) := do
  let tests := (s.plan.paths.flatMap (·.tests)).eraseDups
  let markers := ((s.plan.guard,true) :: (s.plan.guard,false) :: tests).eraseDups
  let observations := tests.filter fun (v,_) => reads v && fromHead v
  let captures := (s.plan.paths.flatMap (·.values)).eraseDups.filter fun (_,v) =>
    match v with
    | .read 0 i => !reads i && s.plan.paths.all (stable · i)
    | _ => false
  let init := s.images s.plan.locals
  let fixed := s.natural ++ domain ++ p.invariant
  let edges ← s.edges
  let cols ← s.ids.mapM (s.coordinate ·)
  let mut out := []
  for t in markers.take 16 do
    let pred := s.regions t.1 t.2
    if pred.any (·.isEmpty) then continue
    let live := preimages edges fixed pred
    let entry := pred.any fun r => !inconsistent (domain ++ [(s.axis 0).mul (-1)] ++
      r.filterMap (·.subst init))
    if live.isEmpty && !entry then continue
    let antecedent ← s.polarity t
    let clause := fun (body : String) => "(" ++ antecedent ++ " → " ++ body ++ ")"
    -- If the old test holds, assume the candidate for that predecessor.
    -- Otherwise the update itself has to restore the equation.
    for j in [2:s.ids.length] do
      let some start := (s.axis j).subst init | continue
      let diff := (s.axis j).minus start
      if pred.all (fun r => equal (fixed ++ r) diff) then continue
      let ok := live.all fun (e,hs) => (diff.subst e.next).any fun x =>
        equal hs x || (pred.any (fun r => r.all (entails hs ·)) &&
          equal (diff :: diff.mul (-1) :: hs) x)
      if ok then out := clause (diff.showAs cols ++ " = (0 : Int)") :: out
    if entry then continue
    -- One incoming edge must capture the cell. Every other edge must
    -- either capture it too or carry the same scalar under the old test.
    -- Replay must prove the source cell still equals the input cell.
    for (id,v) in captures.take 16 do
      let .read 0 i := v | continue
      let image := fun (e : Edge) => s.plan.paths[e.branch]!.values.lookup id
      unless live.any (fun (e,_) => image e == some v) do continue
      let ok := live.all fun (e,hs) =>
        image e == some v || (image e == some (.var id) &&
          pred.any (fun r => r.all (entails hs ·)))
      let .ok index := s.expression #[] false i | continue
      if ok then out := clause ((← s.coordinate id) ++ " = cell xs " ++ index) :: out
    -- Transport a path comparison only when it refers to the same values
    -- and the same version of the array on every possible incoming edge.
    for fact in observations.take 16 do
      let ok := live.all fun (e,_) =>
        let path := s.plan.paths[e.branch]!
        path.tests.contains fact && stable path fact.1
      if ok then out := clause (← s.polarity fact) :: out
  return out.reverse.take 16

end Theseus.Framework.Buffer.Discovery.Space
