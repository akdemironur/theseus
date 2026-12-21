import Theseus.Framework.Discover

/-! Propose relations over the part already visited. Entry and exit
    coverage filter proposals only. Replay must still prove initiation,
    preservation on every branch, and the actual result. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Linear Mutable.Flow

private inductive Side where
  | prefixOf
  | suffixOf

/-- Try both sides of every unsigned local, in declaration order. The
    chosen side must be empty initially and cover the list on every exit.
    No assumption about the path taken between these points is needed. -/
private def frontiers (s : Space) (domain : List Form) (p : Proposal) :
    Except String (List (Side × String)) := do
  let n := s.axis 0
  let initial := s.images s.plan.locals
  let known := domain ++ [n.mul (-1)]
  let hs := s.natural ++ domain ++ p.invariant
  let exits := (s.regions s.plan.guard false).map (hs ++ ·)
  let mut out := #[]
  for (id,j) in s.ids.zipIdx do
    if j < 2 || s.signed.contains id then continue
    let idx := s.axis j
    let some start := idx.subst initial | continue
    let i ← s.coordinate id false
    if entails known start && exits.all (fun e => entails e (n.minus idx)) then
      out := out.push (Side.prefixOf,i)
    if entails known (n.minus start) && exits.all (fun e => entails e idx) then
      out := out.push (Side.suffixOf,i)
  return out.toList

/-- Use one common slice of the input for all projected relations.
    The current array stays intact even when the input slice is empty. -/
def slices (s : Space) (domain : List Form) (p : Proposal) (functions : List String) :
    Except String (List (List String)) := do
  if functions.isEmpty then return [[]]
  let some ret := s.plan.ret | return []
  let value ← s.expression #["s.1"] false ret
  return (← frontiers s domain p).map fun (side,i) =>
    let op := match side with | .prefixOf => "take" | .suffixOf => "drop"
    functions.map fun f => f ++ " (xs." ++ op ++ " " ++ i ++ ") key s.1 " ++ value

/-- First try an unconditional relation at every current index, then
    restrict its premise to each candidate covered side. -/
def witnesses (s : Space) (domain : List Form) (p : Proposal) (functions : List String) :
    Except String (List (List String)) := do
  if functions.isEmpty then return [[]]
  let some ret := s.plan.ret | return []
  let value ← s.expression #["s.1"] false ret
  let make := fun (guard : String) => functions.map fun f =>
    "Each s.1 (fun j v => " ++ guard ++ f ++ " xs key " ++ value ++ " j v)"
  return make "" :: (← frontiers s domain p).map fun (side,i) =>
    match side with
    | .prefixOf => make ("j < " ++ i ++ " → ")
    | .suffixOf => make (i ++ " ≤ j → ")

end Theseus.Framework.Buffer.Discovery.Region
