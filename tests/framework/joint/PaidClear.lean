import OpenClear
import Interleaved

/-! Price the concrete call and recover the exact physical footprint from
    the ledger result, including untouched roots and all spent slots. -/
noncomputable section
namespace Theseus.Tests.JointClient
open Framework Framework.Automatic Library.IntList Applications
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def kept := [1,2,4,5,6,10,11,12,26,27,28]

theorem inventory (V : View) (j : Nat) :
    (Lists.table V).book.owns after j ↔ j ∈ kept := by
  change (∃ a ∈ after, j ∈ Lists.Binding.owned a) ↔ _
  simp [after,rest,pending,kept,Lists.Binding.owned,Lists.payload,or_assoc,or_left_comm,or_comm]

structure EndState (out : Memory) : Prop where
  size : out.blocks.size = 35
  present : ∀ j, j ∈ kept ↔ ∃ b, out.blocks[j]? = some (some b)
  holes : ∀ j, j < 35 → j ∉ kept → out.blocks[j]? = some none

theorem endpoint {V : View} {m : Memory} {outer : List Scope}
    (h : Frame (Lists.table V).book after outer 35 m) : EndState m := by
  refine ⟨h.size,fun j => ?_,fun j lt absent => ?_⟩
  · rw [← inventory V]
    constructor
    · rintro ⟨a,ha,mem⟩
      exact (Lists.table V).book.present (h.live a ha) mem
    · rintro ⟨b,hb⟩
      exact h.cover j b hb
  · have valid : j < m.blocks.size := h.size.symm ▸ lt
    have atSlot : m.blocks[j]? = some m.blocks[j] := by simp [valid]
    cases hb : m.blocks[j] with
    | none => exact atSlot.trans (congrArg some hb)
    | some b =>
      exact (absent ((inventory V j).mp
        (h.cover j b (atSlot.trans (congrArg some hb))))).elim

theorem noDiscount {m : Memory} (h : EndState m) : m.blocks.size ≠ 34 := by
  rw [h.size]
  decide

theorem released {m : Memory} (h : EndState m) :
    m.blocks[18]? = some none ∧ m.blocks[19]? = some none ∧ m.blocks[20]? = some none ∧
    m.blocks[33]? = some none ∧ m.blocks[34]? = some none :=
  ⟨h.holes 18 (by decide) (by decide),h.holes 19 (by decide) (by decide),
    h.holes 20 (by decide) (by decide),h.holes 33 (by decide) (by decide),
    h.holes 34 (by decide) (by decide)⟩

theorem framed (finish : Destroy interleaved concrete) :
    Expression (Lists.table concrete).book interleaved before 33 call .unit after 2 :=
  @fromCaller concrete (provide linked finish)

theorem paid (finish : Destroy interleaved concrete) {m : Memory} {outer : List Scope}
    (γ : GName) (k : Code) (vs : Stack)
    (initial : Frame (Lists.table concrete).book before outer 33 m)
    (ordinary : Object.Ordinary k) :
    Rule γ interleaved (.live (.eval call :: k) vs m) m
      ((Lists.table concrete).book.resources γ before) k vs (fun actual out events =>
        iprop(⌜actual = .value .unit ∧ events = [] ∧ EndState out ∧
          Frame (Lists.table concrete).book after outer 35 out⌝ ∗
          (Lists.table concrete).book.resources γ after)) := by
  apply Rule.consequence (framed finish γ k vs initial ordinary)
  · exact entails_refl
  intro actual out events
  unfold result
  apply Take.pureLeft
  rintro ⟨rfl,rfl,final⟩
  iintro H
  iframe H
  ipureintro
  exact ⟨rfl,rfl,endpoint final,final⟩

#print axioms inventory
#print axioms endpoint
#print axioms noDiscount
#print axioms released
#print axioms framed
#print axioms paid
end Theseus.Tests.JointClient
