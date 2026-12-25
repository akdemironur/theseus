import Theseus.Interface.Calculus

/-! Weighted, finite libraries. The catalogue is fixed before synthesis.
The cost model and the admissible sets of edits are parameters of optimality.
Search for an inexpensive repair never has to reduce a machine transition. -/
namespace Theseus.Interface

abbrev Mask := List Nat

def subsets : List Nat → List Mask
  | [] => [[]]
  | i :: is => let tail := subsets is; tail ++ tail.map (i :: ·)

variable {X : Type}

/-- A finite ordered menu encodes one shared, many-way choice with binary
questions. Only the question number and projected fields appear in a key. -/
def menu (view : List Int) (site : Nat) : List Plan → Plan
  | [] => .closed
  | [x] => x
  | x :: y :: ys => .ask (site,view) x (menu view (site+1) (y :: ys))

structure Catalog (X : Type) where
  dimensions : Nat
  cost : Mask → Nat
  library : Mask → Library X

namespace Catalog

def masks (c : Catalog X) := subsets (List.range c.dimensions)

def works (c : Catalog X) (qs : List X) (test : X → Test) (m : Mask) :=
  (requirements test (c.library m) qs).search.isSome

/-- Every cheaper mask must fail. Strict comparison admits tied optima. -/
def lowerBound (c : Catalog X) (qs : List X) (test : X → Test) (price : Nat) :=
  c.masks.all fun m => decide (price ≤ c.cost m) || !c.works qs test m

def Minimum (c : Catalog X) (p : Program) (qs : List X) (test : X → Test) (m : Mask) :=
  m ∈ c.masks ∧ Derivable p qs test (c.library m) ∧
  ∀ n ∈ c.masks, Derivable p qs test (c.library n) → c.cost m ≤ c.cost n

theorem minimum {c : Catalog X} {p : Program} {qs : List X} {test : X → Test} {m : Mask}
    (valid : m ∈ c.masks) (proof : Derivable p qs test (c.library m))
    (bound : c.lowerBound qs test (c.cost m) = true) : c.Minimum p qs test m := by
  refine ⟨valid, proof, fun n hn possible => ?_⟩
  have row := List.all_eq_true.mp bound n hn
  have yes : c.works qs test n = true := ((normalize ..).mp possible).2
  simpa [yes] using row

theorem impossible {c : Catalog X} {p : Program} {qs : List X} {test : X → Test}
    (h : c.masks.all (fun m => !c.works qs test m) = true) :
    ∀ m ∈ c.masks, ¬ Derivable p qs test (c.library m) := by
  intro m hm d
  have yes : c.works qs test m = true := ((normalize ..).mp d).2
  have no := List.all_eq_true.mp h m hm
  simp [yes] at no

/-- Discovery only. Replay the actual table and the price bound separately. -/
def best (c : Catalog X) (qs : List X) (test : X → Test) : Option Mask :=
  c.masks.foldl (fun best m =>
    if best.any (fun old => c.cost old ≤ c.cost m) then best
    else if c.works qs test m then some m else best) none

end Catalog

/-- Shrinking is optional. Every surviving row is replayed and checked for
membership by the accepting proof. -/
def conflictRows (qs : List X) (test : X → Test) (lib : Library X) : List Nat :=
  let ids := List.range qs.length
  ids.foldl (fun kept i =>
    let rest := kept.erase i
    let core := rest.filterMap (qs[·]?)
    if (requirements test lib core).search.isSome then kept else rest) ids

theorem conflict {qs : List X} {p : Program} {test : X → Test} {lib : Library X}
    (ids : List Nat)
    (bad : (requirements test lib (ids.filterMap (qs[·]?))).search.isSome = false) :
    ¬ Derivable p qs test lib := by
  refine insufficient (core := ids.filterMap (qs[·]?)) ?_ bad
  intro q h
  obtain ⟨_,_,hit⟩ := List.mem_filterMap.mp h
  exact List.mem_of_getElem? hit

end Theseus.Interface
