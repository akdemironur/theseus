import Theseus.Framework.Discover

/-! Recover possible input cells for a symbolic output index. Coordinates
    before the last one are the unmodified loop-head coordinates. A form
    denotes its integer value here, with equality or disequality to zero
    selected by the containing list. Bounds and signed arithmetic need
    separate checks. No path or cell equality is proved by this analysis. -/
namespace Theseus.Framework.Buffer.Discovery.Region
open Mutable.Flow Linear

structure Origin where
  source : Option Form
  equal : List Form
  different : List Form
  deriving BEq, Repr, Inhabited

def embed (f : Form) : Form := ⟨f.coeffs ++ [0], f.bias⟩

def index (s : Space) : Form := ⟨List.replicate s.width 0 ++ [1], 0⟩

/-- A captured subscript can use an older saved value, never a later read. -/
private def valid (limit : Nat) : Val → Bool
  | .var _ | .lit _ => true
  | .read v i => v ≤ limit && valid v i
  | .op _ x y => valid limit x && valid limit y

private structure Store where
  destination : Form
  copy : Option (Nat × Form)

/-- While descending, source denotes a cell in the current version. A hit
    on a copy jumps straight to the version seen by its read. A miss peels
    exactly one store. A computed value has no known input cell. -/
private def walk (stores : Array Store) (fuel version : Nat) (o : Origin)
    (out : Array Origin) : Except String (Array Origin) := do
  if out.size ≥ 64 then throw "more than 64 cell origins"
  let some j := o.source | return out.push o
  let n+1 := version | return out.push o
  let k+1 := fuel | throw "cell origin traversal exceeded the number of stores"
  let some store := stores[n]? | throw "unavailable cell origin version"
  let delta := j.minus store.destination
  let hit := {o with equal := delta :: o.equal, source := store.copy.map Prod.snd}
  let prior := (store.copy.map Prod.fst).getD 0
  let more ← walk stores k prior hit out
  walk stores k n {o with different := delta :: o.different} more

/-- Return alias cases in deterministic hit-before-miss order. Keep even
    contradictory guards for the caller to filter. For tests the path
    records the read version but no separate test-to-store chronology. -/
def origins (s : Space) (path : Path) : Except String (List Origin) := do
  let n := path.writes.length
  if n > 8 then throw "more than 8 stores in cell origin analysis"
  unless path.values.all (fun v => valid n v.2) && path.tests.all (fun t => valid n t.1) do
    throw "unavailable read version in local or condition"
  let mut stores := #[]
  for ((i,x),v) in path.writes.zipIdx do
    unless valid v i && valid v x do throw s!"unavailable read version before store {v}"
    let some dest := s.affine i | throw s!"nonaffine destination at store {v}"
    let copy := match x with
      | .read atVersion j => (s.affine j).map fun f => (atVersion,embed f)
      | _ => none
    stores := stores.push (Store.mk (embed dest) copy)
  return (← walk stores n n ⟨some (index s),[],[]⟩ #[]).toList

end Theseus.Framework.Buffer.Discovery.Region
