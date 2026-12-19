import Theseus.Library.Queue.Representation
import Theseus.Library.Queue.Updates

/-! The two source-level transactions. Field permissions are rewritten
in source order. All untouched cell and storage tickets are framed. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Circular Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {s : Site} {q : Buffer Int}
    {n g h : Nat} {xs : List Int} {x y : Int} {a : Addr} {b c : Block}

theorem heap_retired (runtime : m.constantFloor = none) (n : Nat) :
    heap γ m ⊢ heap γ (retired m n) := by
  refine heap.transport ?_ runtime
  intro j b hb
  exact (retired_at n (Array.getElem?_eq_some_iff.mp hb).choose).trans hb

theorem fields.push (ready : Ready m s q) (x : Int) :
    heap γ m ∗ fields γ s q ⊢ |==>
      (heap γ (store m s q .count (q.count+1)) ∗ fields γ s (q.append x)) := by
  simp only [fields,fieldOwn,Field.value,Buffer.append,store]
  iintro ⟨W,D,C,H,N⟩
  have upd := Indexed.write (γ := γ) (w := .num ↑(q.count+1)) (ready.fields .count) trivial
  simp only [Field.value] at upd
  imod upd $$ [$W $N] with ⟨W,N⟩
  imodintro
  iframe

theorem fields.pop (ready : Ready m s q) :
    heap γ m ∗ fields γ s q ⊢ |==>
      (heap γ (store (store m s q .head q.advance.head) s (moved q) .count q.advance.count) ∗
        fields γ s q.advance) := by
  have head := Indexed.write (γ := γ) (w := .num q.advance.head) (ready.fields .head) trivial
  have count := Indexed.write (γ := γ) (w := .num q.advance.count)
    (ready.advanced.fields .count) trivial
  simp only [fields,fieldOwn,Field.value,Buffer.advance,store,moved] at head count ⊢
  iintro ⟨W,D,C,H,N⟩
  imod head $$ [$W $H] with ⟨W,H⟩
  imod count $$ [$W $N] with ⟨W,N⟩
  imodintro
  iframe

theorem push_update (ready : Ready m s q)
    (atIndex : q.cells[slot q.capacity q.head q.count]? = some y)
    (target : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (x : Int) :
    heap γ m ∗ fields γ s q ∗ slice γ s.base g q.cells ⊢ |==>
      (heap γ (pushAfter m s q b x) ∗ fields γ s (q.append x) ∗
        slice γ s.base g (q.append x).cells) := by
  have set := slice.update (γ := γ) (a := s.base) atIndex target x
  change heap γ m ∗ slice γ s.base g q.cells ⊢ |==>
    (heap γ (fill m s q b x) ∗ slice γ s.base g (q.append x).cells) at set
  iintro ⟨W,H,A⟩
  imod set $$ [$W $A] with ⟨W,A⟩
  imod fields.push (ready.filled b x) x $$ [$W $H] with ⟨W,H⟩
  imodintro
  unfold pushAfter
  iframe H A
  iapply heap_retired _ 2 $$ W
  exact ready.runtime

theorem pop_update (ready : Ready m s q) (target : Slot m a c h .int .live (.num y))
    (outside : s.outside a) (x : Int) :
    heap γ m ∗ fields γ s q ∗ output a h y γ ⊢ |==>
      (heap γ (popAfter m s q a c x) ∗ fields γ s q.advance ∗ output a h x γ) := by
  unfold output integer popAfter
  iintro ⟨W,H,B⟩
  imod Indexed.write (w := .num x) target trivial $$ [$W $B] with ⟨W,B⟩
  imod fields.pop (ready.frame outside c (.num x)) $$ [$W $H] with ⟨W,H⟩
  imodintro
  iframe H B
  iapply heap_retired _ 1 $$ W
  exact ready.runtime

private theorem owned (s : Site) (f : Field) : s.ownsBlock (f.addr s).block :=
  ⟨Nat.le_of_lt (f.address s).1,(f.address s).2⟩

theorem push_changes (ready : Ready m s q) (room : xs.length < n)
    (target : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (x : Int) : Changes m (pushAfter m s q b x) 2 (pushWrites s n xs) := by
  have first := Changes.write (W := pushWrites s n xs) target (.num x) ⟨room,.inr rfl⟩
  have count := Changes.write (W := pushWrites s n xs) ((ready.filled b x).fields .count)
    (.num ↑(q.count+1)) ⟨room,.inl (owned _ _)⟩
  exact (first.trans count).trans (Changes.holes _ 2 _)

theorem pop_changes (ready : Ready m s q) (target : Slot m a c h .int .live (.num y))
    (outside : s.outside a) (x : Int) (xs : List Int) :
    Changes m (popAfter m s q a c x) 1 (popWrites s a (x :: xs)) := by
  let W := popWrites s a (x :: xs)
  have first := Changes.write (W := W) target (.num x) ⟨by simp,.inr rfl⟩
  have prior := ready.frame outside c (.num x)
  have head := Changes.write (W := W) (prior.fields .head)
    (.num q.advance.head) ⟨by simp,.inl (owned _ _)⟩
  have count := Changes.write (W := W) (prior.advanced.fields .count)
    (.num q.advance.count) ⟨by simp,.inl (owned _ _)⟩
  exact ((first.trans head).trans count).trans (Changes.holes _ 1 _)

end Theseus.Library.Queue
