import tests.framework.partial.InteractionCleanup
import tests.framework.partial.Manual

/-! Two loop proofs crossed with two activation cleanup proofs at one
    typed boundary. All four paths use the same selected method, entry,
    primitive deletion, key loan and caller. -/
noncomputable section
namespace Theseus.Tests.Interaction
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open JointPartial
open JointDrain (first)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Loop := ∀ {γ m s xs a key}, SeparateLoop.Run (model γ m s xs a key) γ site

theorem explicitLoop : Loop := by
  intro γ m s xs a key
  exact Manual.run laws Separate.Partial.byHandCost Separate.Partial.byHandOwn

theorem derivedLoop : Loop := by
  intro γ m s xs a key
  have lo : (model γ m s xs a key).Laws γ site := laws
  exact ⟨fun live ordinary => lo.atTest live ordinary⟩

variable {γ : GName} {m : Memory} {s : Site} {xs : List Node} {a : Addr}
    {key : Int} {k : Code} {vs : Stack} {b : Block} {g : Nat}

/-- Fix the final memory before instantiating the call order. The chosen
    cleanup must close the very state delivered by the chosen loop. -/
theorem execute (loop : Loop) (finish : Closing) (γ : GName) (vs : Stack)
    (ordinary : Object.Ordinary k) (ready : Ready m s xs) (guard : Guarded m)
    (apart : ¬footprint s xs a.block) (slot : Slot m a b g .int .live (.num key))
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    ∃ out, ∀ info order args, gather order args = ([.ptr s.loc,.loc a],vs) →
      Closure γ m s xs key (.invoke info drainDecl.key order :: k) k args vs out := by
  let D := model γ m s xs a key
  have init : D.Live (first m xs) := start ready guard apart slot room
  have run : SeparateLoop.Run D γ site := loop
  obtain ⟨z,ended,paid,path⟩ := run.atTest (k := tail k) (vs := vs) init ordinary
  refine ⟨D.returned z,?_⟩
  intro info order args given
  have begin := enter (info := info) ready slot ordinary (by omega) given
  exact finish (a := a) (z := z) init ended paid (begin.trans path)

theorem invoke (loop : Loop) (finish : Closing) : Separate.Partial.Target := by
  intro γ s xs a g key m k vs ordinary live apart room info order args given
  have see : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢ ⌜Ready m s xs⌝ := by
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  have loan : heap γ m ∗ (representation γ s xs ∗ integer γ a g key) ⊢
      ⌜∃ b, Slot m a b g .int .live (.num key)⌝ := by
    iintro ⟨W,-,K⟩
    iapply Indexed.agreement $$ [$W $K]
  apply Rule.inspect see
  intro ready
  apply Rule.inspect loan
  rintro ⟨b,slot⟩
  obtain ⟨out,run⟩ := execute loop finish γ vs ordinary ready live.2.1 apart slot room
  obtain ⟨spec,path,change⟩ := run info order args given
  refine Rule.lift (out := out) (exit := .value .unit) (word := []) path ?_
  dsimp only [JointPartial.post]
  iintro ⟨W,P,K⟩
  imod change $$ [$W $P] with ⟨W,P⟩
  imodintro
  iframe W P K
  ipureintro
  exact ⟨rfl,rfl,spec.ready.live (spec.dead 0 live.2.1),spec⟩

theorem direct : Separate.Partial.Target := invoke explicitLoop Hand.finish
theorem inferredLoop : Separate.Partial.Target := invoke derivedLoop Hand.finish
theorem composedCleanup : Separate.Partial.Target := invoke explicitLoop Composed.finish
theorem both : Separate.Partial.Target := invoke derivedLoop Composed.finish

open JointPartial.Witness

/-- The inventory update is at the same endpoint as every permitted
    machine segment. Keep the caller's unrelated generation-two cell. -/
theorem whole (loop : Loop) (finish : Closing) (h : Initial m xs key) (γ : GName) :
    Whole γ m xs key (2*(consumed key xs).length+2) (suffix key xs) := by
  have ordinary : Object.Ordinary [] := fun _ _ => rfl
  obtain ⟨out,run⟩ := execute loop finish γ [] ordinary h.ready h.guard h.outside h.keySlot h.room
  obtain ⟨spec,_,change⟩ := run default [0,1] [.loc ref,.ptr receiver.loc] rfl
  refine ⟨out,spec,spec.size,rfl,
    spec.outside _ (Array.getElem?_eq_some_iff.mp h.frame.present).choose h.disjoint,
    fun info order args given => (run info order args given).2.1,?_⟩
  dsimp only [Witness.pre]
  iintro ⟨W,P,K,F⟩
  imod change $$ [$W $P] with ⟨W,P⟩
  imodintro
  iframe

namespace Direct
theorem partialCase (γ : GName) : Whole γ (populated 7) input 7 6 [z] :=
  whole explicitLoop Hand.finish (filled 7) γ
theorem completeCase (γ : GName) : Whole γ (populated 9) input 9 8 [] :=
  whole explicitLoop Hand.finish (filled 9) γ
theorem emptyCase (γ : GName) : Whole γ vacant [] 7 2 [] :=
  whole explicitLoop Hand.finish empty γ
end Direct

namespace InferredLoop
theorem partialCase (γ : GName) : Whole γ (populated 7) input 7 6 [z] :=
  whole derivedLoop Hand.finish (filled 7) γ
theorem completeCase (γ : GName) : Whole γ (populated 9) input 9 8 [] :=
  whole derivedLoop Hand.finish (filled 9) γ
theorem emptyCase (γ : GName) : Whole γ vacant [] 7 2 [] :=
  whole derivedLoop Hand.finish empty γ
end InferredLoop

namespace ComposedCleanup
theorem partialCase (γ : GName) : Whole γ (populated 7) input 7 6 [z] :=
  whole explicitLoop Composed.finish (filled 7) γ
theorem completeCase (γ : GName) : Whole γ (populated 9) input 9 8 [] :=
  whole explicitLoop Composed.finish (filled 9) γ
theorem emptyCase (γ : GName) : Whole γ vacant [] 7 2 [] :=
  whole explicitLoop Composed.finish empty γ
end ComposedCleanup

namespace Both
theorem partialCase (γ : GName) : Whole γ (populated 7) input 7 6 [z] :=
  whole derivedLoop Composed.finish (filled 7) γ
theorem completeCase (γ : GName) : Whole γ (populated 9) input 9 8 [] :=
  whole derivedLoop Composed.finish (filled 9) γ
theorem emptyCase (γ : GName) : Whole γ vacant [] 7 2 [] :=
  whole derivedLoop Composed.finish empty γ
end Both

#print axioms direct
#print axioms inferredLoop
#print axioms composedCleanup
#print axioms both
#print axioms Direct.partialCase
#print axioms Direct.completeCase
#print axioms Direct.emptyCase
#print axioms InferredLoop.partialCase
#print axioms InferredLoop.completeCase
#print axioms InferredLoop.emptyCase
#print axioms ComposedCleanup.partialCase
#print axioms ComposedCleanup.completeCase
#print axioms ComposedCleanup.emptyCase
#print axioms Both.partialCase
#print axioms Both.completeCase
#print axioms Both.emptyCase

end Theseus.Tests.Interaction
