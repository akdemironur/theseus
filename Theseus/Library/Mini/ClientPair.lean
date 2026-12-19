import Theseus.Library.Mini.ClientPush

/-! Starting from empty, the two external pushes allocate one and
then two slots. The first dynamic element is copied, then destroyed.
A borrow of the new first element is available for the handler tests. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Pair (a : Input) (q : State) : Prop where
  size : q.size = 2
  capacity : q.cap = 2
  contents : q.contents = [a.x,a.y]

variable {c : Views} {g : File} {d : Owners} {m : Memory} {p : Program} {a : Input}
  {γ : GName} {k : Code} {w : Word} {Φ : Post} {r : Plan} {q : State}

theorem readAt {j : Nat} {n : Int} (hit : q.contents[j]? = some n) :
    ∃ x, q.Borrow j x ∧ x.value = n := by
  simp only [State.contents,values,List.getElem?_map] at hit
  exact Option.map_eq_some_iff.mp hit

theorem Pair.first (h : Pair a q) : ∃ x, q.Borrow 0 x ∧ x.value = a.x :=
  readAt (by rw [h.contents]; rfl)

theorem Pair.last (h : Pair a q) : ∃ x, q.Borrow a.index x ∧ x.value = a.last := by
  apply readAt
  rw [h.contents]
  unfold Input.last Input.index
  cases a.useRight <;> rfl

theorem counted_one {q : State} (size : q.size = 1) :
    counted (unlimited 0) q.items = unlimited 1 := by
  unfold State.size at size
  obtain ⟨x,h⟩ := List.length_eq_one_iff.mp size
  rw [h]; rfl

theorem fill (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d none (State.empty r) m) (first : d.first.value = a.x)
    (second : d.second.value = a.y) (ord : Object.Ordinary k) (safe : Safe k)
    (room : m.blocks.size ≤ 22)
    (next : ∀ u out word, Frame c g d none u out → Pair a u → out.blocks.size ≤ 83 →
      heap γ out ∗ c.loan γ d u (unlimited 1) ∗ d.sources c γ u.plan ⊢
        wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d (State.empty r) Budget.initial ∗ d.sources c γ r ⊢
      wp p (.live ((pushes g).map Instr.exec ++ k) [] m) w Φ := by
  have one : Append.Input c.lv.borrow m d.site (State.empty r) d.first :=
    .inr ⟨c.lv.source h.first,first.symm ▸ ok.fits.1,h.first_safe⟩
  have more : Object.Ordinary (.exec (modify g.vector pushName (g.pos 8 3)
      (external g.rhs (g.pos 8 15))) :: k) := ord
  apply pushLocal (n := 0) spec ok h one (h.left ok) Budget.initial_legal rfl
    (by change 0 < limit; decide) more safe (by change m.blocks.size+9*0+26 ≤ 2^31; omega)
  intro u mid after same size contents cap frontier
  change u.size = 0+1 at size
  change u.plan = r at same
  change u.cap = 1 at cap
  change mid.blocks.size = m.blocks.size + (9*0+26) at frontier
  have two : Append.Input c.lv.borrow mid d.site u d.second :=
    .inr ⟨c.lv.source after.second,second.symm ▸ ok.fits.2.1,after.second_safe⟩
  apply pushLocal (n := 0) spec ok after two (after.right ok) Budget.initial_legal
    (by omega) (by unfold limit; omega) ord safe (by omega)
  intro v out last shared final result capacity bound
  have pair : Pair a v := by
    refine ⟨by omega,?_,?_⟩
    · rw [capacity,Push.next,size]; rfl
    · rw [result,contents,first,second]; rfl
  rw [counted_one size,← same,← shared]
  exact next v out _ last pair (by omega)

end Theseus.Library.Mini.Caller
