import Theseus.Library.Ring.Representation
import Theseus.Library.Ring.Pop

/-! The nonempty public rule consumes the logical head. The corresponding
physical cell remains initialized and the caller keeps the allocation. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular Iris Iris.BI

def popWrites (s : Site) (j : Nat) : Prop :=
  j = s.front.block ∨ j = s.used.block

def View.afterPop (V : View) (s : Site) (n : Nat) (γ : GName) (x : Int)
    (xs : List Int) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.num x) ∧ ev = Pop.events m ∧ V.live s n out ∧
    Changes m out 12 (popWrites s)⌝ ∗ V.own s n γ xs)

def Remove (p : Program) (V : View) : Prop :=
  ∀ s n x xs γ m k vs, V.live s n m → Object.Ordinary k → m.blocks.size + 12 ≤ 2^31 →
    Invocation γ p popFrontName [.ptr s.loc] m (V.own s n γ (x :: xs))
      k vs (V.afterPop s n γ x xs m)

local bi (IProp CppGF)
variable {s : Site} {p : Program} {m : Memory} {q : Buffer Int} {γ : GName} {n : Nat}
  {xs : List Int} {b c u : Block}

theorem expose_single {Q : Ensures} {state : State} {k : Code} {vs : Stack}
    (live : Live s n m)
    (proof : ∀ {q b c u}, Represents q n xs → Ready s m q b c u →
      Rule γ p state m (ownBuffer s γ q) k vs Q) :
    Rule γ p state m (representation s n γ xs) k vs Q := by
  intro hist post F next
  unfold representation ownBuffer
  iintro ⟨W,⟨%q,%rep,A,B,C⟩,R⟩
  ihave %found := ready live rep $$ [$W $A]
  obtain ⟨b,c,u,r⟩ := found
  iapply proof rep r hist post F next
  unfold ownBuffer
  iframe

theorem pop_changes (r : Ready s m q b c u) :
    Changes m (Method.padded (Pop.updated s q m c u) 12) 12 (popWrites s) :=
  (Changes.write (W := popWrites s) r.index _ (.inl rfl)).trans <|
    (Changes.write (Pop.after_index r) _ (.inr rfl)).trans (Changes.holes _ 12 _)

theorem pop_update (r : Ready s m q b c u) :
    heap γ m ∗ ownBuffer s γ q ⊢ |==>
      (heap γ (Method.padded (Pop.updated s q m c u) 12) ∗ ownBuffer s γ q.advance) := by
  simp only [ownBuffer,fields,Indices.own,Counts.own,Buffer.advance]
  iintro ⟨H,⟨D,F,U,L⟩,A,S⟩
  imod Indexed.write (w := .num (slot q.capacity q.head 1)) r.index trivial $$
    [$H $F] with ⟨H,F⟩
  have after := Pop.after_index r
  unfold shifted at after
  imod Indexed.write (w := .num (q.count-1 : Nat)) after trivial $$ [$H $U] with ⟨H,U⟩
  imodintro
  iframe D F U L A S
  unfold Pop.updated shifted
  iapply heap_padded _ 12 $$ H
  exact r.layout.receiver.runtime

theorem pop_spec (link : Header.Linked library p) : Remove p concrete := by
  intro s n x xs γ m k vs live phase space i order stack hd
  change Live s n m at live
  refine expose_single (xs := x :: xs) live ?_
  intro q b c u rep r
  apply Rule.inspect (φ := ∃ z, Slot m (Pop.head s q) z s.gen .int .live (.num x))
  · unfold ownBuffer
    iintro ⟨H,-,A,-⟩
    ihave %cell := slice.lookup rep.front $$ [$H $A]
    ipureintro
    exact cell
  rintro ⟨z,cell⟩
  obtain ⟨b',f,layout,hf,h,direct⟩ := live.layout
  cases Option.some.inj (Option.some.inj (layout.receiver.present.symm.trans r.layout.receiver.present))
  have change := pop_changes r
  have path := pop_front (i := i) link r hf h direct cell (rep.capacity.symm ▸ rep.head)
    (by simp [rep.count]) (by rw [rep.count,rep.capacity]; exact rep.bound)
    (rep.capacity.symm ▸ live.capacity.2) hd phase space
  refine Rule.lift (exit := .value (.num x))
    (out := Method.padded (Pop.updated s q m c u) 12) path ?_
  dsimp only [View.afterPop,concrete,representation]
  iintro ⟨H,A⟩
  imod pop_update r $$ [$H $A] with ⟨H,A⟩
  imodintro
  iframe H
  isplitr
  · ipureintro
    exact ⟨rfl,rfl,live.stable change,change⟩
  iexists q.advance
  iframe A
  ipureintro
  exact rep.advance

end Theseus.Library.Ring
