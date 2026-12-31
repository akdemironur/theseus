import Theseus.Framework.RegionDiscover
import Lean

/-! Small controls for symbolic origins, the descending fixed point,
    malformed snapshots and correlation with a returned witness. -/
namespace RegionChecks
open Theseus Framework Framework.Buffer Discovery Discovery.Region Mutable.Flow

private def space := Space.ofPlan { (default : Plan) with len := "size" }
private def row (stores : List (Val × Val)) : Path := ⟨[],[],stores⟩
private def two (version : Nat) : Path :=
  row [(.lit 0,.read 0 (.lit 1)),(.lit 1,.read version (.lit 0))]

/-- First hit is the most recent store. Its captured value can come
    from the input or a previous write, even with identical indices. -/
private def fromCells (p : Path) : List (Option Int) :=
  match origins space p with
  | .ok candidates => candidates.map fun o => o.source.map (·.bias)
  | .error _ => []

example : fromCells (two 0) = [some 0, some 1, some 0] := by decide +kernel
example : fromCells (two 1) = [some 1, some 0, some 1, some 0] := by decide +kernel
example : fromCells (row [(.lit 0,.lit 1)]) = [none,some 0] := by decide +kernel

private def rejected (p : Path) (why : String) :=
  match origins space p with
  | .error e => e == why
  | _ => false

example : rejected (two 2) "unavailable read version before store 1" := by decide +kernel
example : rejected (row (List.replicate 9 (.lit 0,.lit 0)))
    "more than 8 stores in cell origin analysis" := by decide +kernel
example : (fromCells (row (List.replicate 7 (.lit 0,.read 0 (.lit 0))))).length = 8 := by decide +kernel
example : rejected (row ((List.range 7).map fun i => (.lit 0,.read i (.lit 0))))
    "more than 64 cell origins" := by decide +kernel

/-- The last cell cannot lose the fact until at least the second pass.
    An edge label restores the guarantee for any incoming value. -/
private def reach (labels : List String) :=
  match propagate #[[],["known"],["known"]] [⟨0,some 1,2,labels⟩,⟨1,some 0,1,[]⟩] with
  | .ok (facts,_) => facts.toList
  | .error _ => []

example : reach [] = [[],[],[]] := by decide +kernel
example : reach ["known"] = [[],[],["known"]] := by decide +kernel

private def hidden : Mutable.Post := fun xs _ a v =>
  ∃ i : Nat, (v = .num i → a.take i = xs) ∧ (True → a.Perm xs)

private def correlated : Mutable.Post := fun xs _ a v =>
  ∃ i : Nat, .num i = v ∧ xs = a.take i ∧ a.Perm xs

private def unknown : Mutable.Post := fun xs _ a v =>
  ∃ i : Nat, v = .num 0 ∧ a.take i = xs

private def swapped : Mutable.Post := fun xs _ a _ => xs.reverse = a

open Lean in
run_meta do
  for (n,perm,points,slices) in [(``hidden,false,0,0),(``correlated,true,0,1),
      (``unknown,false,0,0),(``swapped,false,1,0)] do
    let p ← project n
    unless p.perm == perm && p.point.size == points && p.slice.size == slices do
      throwError "unexpected projection from {n}"

end RegionChecks
