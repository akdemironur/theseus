import Theseus.Library.Ring.Rotate
import Theseus.Library.Ring.CountRules
import Theseus.Library.Ring.Model
import Theseus.Logic.Invocation

/-! The metadata view of a ring tracks its capacity, count and head.
Both helper calls retain the capacity ticket and all framed resources.
The full branch writes only the head. Pop updates head then count. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

structure Indices extends Counts where
  front : Addr
  frontGen : Nat
  separate : front.block ≠ used.block

namespace Indices

def live (s : Indices) (m : Memory) : Prop :=
  ∃ b, s.toCounts.Layout m b ∧ Counts.binding b headId s.front

def own (s : Indices) (γ : GName) (head count cap : Nat) := iprop(
  cell γ s.front s.frontGen .ulong .live (.num head) ∗ s.toCounts.own γ (count,cap))

def writes (s : Indices) (pop : Bool) (j : Nat) : Prop :=
  j = s.front.block ∨ (pop = true ∧ j = s.used.block)

def result (s : Indices) (γ : GName) (m : Memory) (head count cap : Nat)
    (pop : Bool) : Ensures :=
  fun e out ev => iprop(⌜e = .value .unit ∧ ev = rotationEvents m ∧ s.live out ∧
    Changes m out 8 (s.writes pop)⌝ ∗ s.own γ head count cap)

variable {s : Indices} {m out : Memory} {p : Program} {γ : GName} {k : Code} {vs : Stack}
  {head count cap : Nat} {d : Nat} {W : Nat → Prop}

theorem stable (live : s.live m) (step : Changes m out d W) : s.live out := by
  obtain ⟨b,h,head⟩ := live
  have r := h.receiver
  obtain ⟨cells,hb⟩ := step.shape _ _ r.present
  exact ⟨{b with cells},⟨{r with present := hb, runtime := step.runtime r.runtime},
    h.self,h.used,h.limit⟩,head⟩

def slots (s : Indices) (m : Memory) (head count cap : Nat) : Prop :=
  (∃ c, Slot m s.front c s.frontGen .ulong .live (.num head)) ∧
  (∃ u, Slot m s.used u s.usedGen .ulong .live (.num count)) ∧
  (∃ z, Slot m s.limit z s.limitGen .ulong .live (.num cap))

theorem read : heap γ m ∗ s.own γ head count cap ⊢ ⌜s.slots m head count cap⌝ := by
  unfold own Counts.own
  iintro ⟨H,C,U,L⟩
  ihave %hc := Indexed.agreement $$ [$H $C]
  ihave %hu := Indexed.agreement $$ [$H $U]
  ihave %hl := Indexed.agreement $$ [$H $L]
  ipureintro
  exact ⟨hc,hu,hl⟩

theorem retire (runtime : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 8) := by
  refine heap.transport ?_ runtime
  intro j b hb
  exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 8).trans hb

theorem rotate_spec (link : Header.Linked library p) (live : s.live m)
    (bound : head < cap) (limit : cap < 2^64) (phase : Object.Ordinary k)
    (room : m.blocks.size + 8 ≤ 2^31) :
    Invocation γ p rotateName [.ptr s.loc] m (s.own γ head cap cap) k vs
      (s.result γ m (slot cap head 1) cap cap false) := by
  intro i order stack hd
  apply Rule.inspect read
  rintro ⟨⟨c,index⟩,_,⟨z,len⟩⟩
  obtain ⟨b,h,hf⟩ := live
  obtain ⟨field,found,fd⟩ := h.limit
  let mid := shifted m s.front c cap head
  let out := Method.padded mid 8
  have change : Changes m out 8 (s.writes false) :=
    (Changes.write (W := s.writes false) index _ (.inl rfl)).trans (Changes.holes mid 8 _)
  refine Rule.lift (out := out) (exit := .value .unit)
    (rotate link h.receiver h.self ⟨field,s.limit,z,s.limitGen,found,fd,len⟩
      hf index bound limit hd phase room) ?_
  unfold result own
  iintro ⟨H,C,A⟩
  imod Indexed.write (w := .num (slot cap head 1)) index trivial $$ [$H $C] with ⟨H,C⟩
  imodintro
  iframe C A
  isplitl [H]
  · unfold out mid shifted
    iapply retire _ $$ H
    exact h.receiver.runtime
  ipureintro
  exact ⟨rfl,rfl,stable ⟨b,h,hf⟩ change,change⟩

theorem advance_spec (link : Header.Linked library p) (live : s.live m)
    (bound : head < cap) (positive : 0 < count) (valid : count ≤ cap)
    (limit : cap < 2^64) (phase : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    Invocation γ p incrementFrontName [.ptr s.loc] m (s.own γ head count cap) k vs
      (s.result γ m (slot cap head 1) (count-1) cap true) := by
  intro i order stack hd
  apply Rule.inspect read
  rintro ⟨⟨c,index⟩,⟨u,size⟩,⟨z,len⟩⟩
  obtain ⟨b,h,hf⟩ := live
  obtain ⟨field,found,fd⟩ := h.limit
  let mid := shifted m s.front c cap head
  let endMem := put mid s.used u (.num (count-1 : Nat))
  let out := Method.padded endMem 8
  have after : Slot mid s.used u s.usedGen .ulong .live (.num count) :=
    size.transport (by simp [mid,shifted,put,s.separate]) h.receiver.runtime
  have change : Changes m out 8 (s.writes true) :=
    (Changes.write (W := s.writes true) index _ (.inl rfl)).trans <|
      (Changes.write after _ (.inr ⟨rfl,rfl⟩)).trans (Changes.holes endMem 8 _)
  refine Rule.lift (out := out) (exit := .value .unit)
    (increment_front link h.receiver h.self ⟨field,s.limit,z,s.limitGen,found,fd,len⟩
      hf index bound h.used size s.separate positive valid limit hd phase room) ?_
  simp only [result,own,Counts.own]
  iintro ⟨H,C,U,L⟩
  imod Indexed.write (w := .num (slot cap head 1)) index trivial $$ [$H $C] with ⟨H,C⟩
  unfold mid shifted at after
  imod Indexed.write (w := .num (count-1 : Nat)) after trivial $$ [$H $U] with ⟨H,U⟩
  imodintro
  iframe C U L
  isplitl [H]
  · unfold out endMem mid shifted
    iapply retire _ $$ H
    exact h.receiver.runtime
  ipureintro
  exact ⟨trivial,trivial,stable ⟨b,h,hf⟩ change,change⟩

/-- For a full represented ring, the helper produces exactly the
metadata required by the overwrite. The backing write is still owed. -/
theorem full_step {q : Buffer Int} {xs : List Int}
    (link : Header.Linked library p) (live : s.live m)
    (rep : Represents q cap xs) (full : xs.length = cap) (x : Int)
    (limit : cap < 2^64) (phase : Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2^31) :
    let next := Model.push q x
    Invocation γ p rotateName [.ptr s.loc] m (s.own γ q.head q.count q.capacity) k vs
      (s.result γ m next.head next.count q.capacity false) := by
  obtain ⟨_,front,size⟩ := Model.overwrite rep full x
  dsimp only
  rw [front,size,rep.capacity,rep.count,full]
  exact rotate_spec link live rep.head limit phase room

end Indices
end Theseus.Library.Ring
