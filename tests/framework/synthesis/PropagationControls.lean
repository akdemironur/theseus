import PropagationReverse
import PropagationStride
import PropagationScan
import PropagationErase
import PropagationSeries
import PropagationChecksum
import RecurrenceControls

namespace Theseus.Tests.PropagationControls
open Framework Framework.Propagation Logic Logic.Indexed PropagationCases

/-- Widening covers the image of every reachable numeric state,
including when it runs out of fuel before stabilizing. -/
theorem widened (p : Profile) (n : Nat) :
    (iterate p true 0).upper.covers p (start n) ∧
    ∀ i v, (iterate p true i).upper.covers p v → v.x < v.size →
      (iterate p true (i+1)).upper.covers p (move p v) :=
  ⟨⟨Nat.zero_le _,Nat.le_refl _⟩,fun _ _ h go => widening_sound (image_sound h go)⟩

theorem excluded (l : Loop) (arm : Method) :
    ¬holds (proposal l arm).facts (move (profile l) (start 0)) :=
  (examples (PropagationCases.checked l arm)).2.2

theorem unprovedGhost (l : Loop) (arm : Method) :
    ¬holds (proposal l arm).facts ⟨1,0,1,0⟩ := by
  intro bad
  have ok := PropagationCases.checked l arm
  have positive := ok.positive
  have x : 0 = (profile l).pace * 1 := (ok.read bad).stride
  omega

theorem changedStride (arm : Method) :
    ¬holds (proposal .stride arm).facts (move ⟨2,0,false⟩ (start 5)) := by
  intro bad
  have eq : 2 = 3*1 := ((PropagationCases.checked .stride arm).read bad).stride
  contradiction

theorem stalled :
    infer ⟨0,0,false⟩ .branch = .error .outsideDomain ∧
      ¬rank (move ⟨0,0,false⟩ (start 5)) < rank (start 5) :=
  ⟨rfl,Nat.lt_irrefl _⟩

/-- The same prestate can describe two different outcomes after
forgetting the key. The physical test still distinguishes them. -/
theorem terminal (key : Int) (i : Nat) (m : Memory) :
    Applications.Seek.Operations.Tested .object key (i,[key]) m false (Library.Method.padded m 3) ∧
    Applications.Seek.Operations.Tested .object key (i,[key+1]) m true (Library.Method.padded m 3) ∧
    (Library.Method.padded m 3).blocks.size ≠ m.blocks.size + charge (profile .scan) .exhausted ∧
    (Library.Method.padded m 3).blocks.size ≠ m.blocks.size + charge (profile .scan) .back := by
  refine ⟨.found _ _ _,.advance _ _ _ _ (by omega),?_⟩
  simp [charge,profile]

theorem overflow :
    let u := RecurrenceCases.checksum.pair.run RecurrenceCases.zero 65535
    Fits (u.x+1) ∧ ¬ RecurrenceCases.checksum.pair.Safe u ∧
      integerOp .int "+" u.y (u.x+1) = .error (.ub "signed integer overflow") :=
  RecurrenceControls.tooLarge

noncomputable section
open Iris Iris.BI Library.IntList
local bi (IProp CppGF)

/-- Overlap the owned middle of the actual erase fixture at the second
cell. The frame cannot use the same address, even with another generation. -/
theorem overlap (γ : GName) (a : Addr) (g h : Nat) :
    slice γ a g (Erase.erased [3,3,5] 3) ∗ slice γ (advance a 1) h [3] ⊢ False := by
  refine (slice.disjoint (i := 1) (j := 0) (by decide) (by decide)).trans ?_
  iintro %bad
  exact (bad rfl).elim

theorem staleGeneration (γ : GName) {m : Memory} {n : Node} {tail newHead : Addr}
    (current : NodeAt m n tail) :
    heap γ m ∗ cell γ n.next 1 ptrTy .live (.ptr newHead) ⊢ False :=
  Indexed.wrong_generation current.next.present (by rw [current.next.gen]; decide)
end

#print axioms terminal
#print axioms overlap
#print axioms staleGeneration
end Theseus.Tests.PropagationControls
