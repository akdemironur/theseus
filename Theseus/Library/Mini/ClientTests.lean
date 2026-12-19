import Theseus.Library.Mini.ClientBinary

/-! Handler assertions check the exception, destruction budget and
elements observed through the vector. Address equality concerns the
same first element, whose identity is preserved by rollback. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed

structure Handler (g : File) (s : Site) (q : State) (x : Item) (m : Memory)
    (id : String) (code : Int) : Prop where
  vector : m.lookup g.vector = .ok (.loc s.loc)
  plan : m.lookup g.plan = .ok (.loc q.plan.loc)
  saved : ∃ a blk, m.lookup g.keep = .ok (.loc a) ∧ Slot m a blk 0 ptrTy .live (.ptr x.loc)
  caught : ∃ a blk, m.lookup id = .ok (.loc a) ∧ Slot m a blk 0 .int .live (.num code)

namespace Observation
variable {c : Views} {s : Site} {q : State} {b : Budget} {m : Memory}
  {p : Program} {g : File} {a : Input} {x : Item} {id : String} {code : Int} {row col : Nat}

theorem check (spec : Spec p c) (h : Handler g s q x m id code)
    (lo : Fits code) (hi : Fits b.destroyed) :
    Observation p c s q b m (checkCounters g row id code b.destroyed) (.num 0) 0 := by
  obtain ⟨_,_,name,slot⟩ := h.caught
  exact either (binary (fromLocal name slot (by intro he; cases he))
    (number lo) rfl rfl rfl (by intros; contradiction) eqInt)
    (binary (counter spec h.plan) (number hi) rfl rfl rfl (by intros; contradiction) eqInt)

theorem saved (spec : Spec p c) (h : Handler g s q x m id code)
    (view : q.Borrow 0 x) :
    Observation p c s q b m (addressTest g row col) (.num 0) 2 := by
  obtain ⟨_,_,name,slot⟩ := h.saved
  exact binary (address spec h.vector view) (fromLocal name slot (by intro he; cases he))
    rfl rfl rfl (by rintro _ _ h k; cases h; cases k; rfl) eqPtr

theorem getterOutside {key fn pos num : String} :
    Scalar.region? p (value .bool pos) "!=" (getter key fn pos) (lit num 2) = none := by
  unfold Scalar.region?
  simp [getter,constant,Scalar.lower?,guard]

theorem copied (spec : Spec p c) (h : Handler g s q x m g.copyCode 72)
    (view : q.Borrow 0 x) (pair : Pair a q) (ok : Valid g a)
    (cost : b.destroyed = a.afterCopy) :
    Observation p c s q b m (copyTest g a) (.num 0) 4 := by
  have fit : Fits b.destroyed := by
    have := ok.prefixSize; rw [cost]; unfold Input.afterCopy Fits; omega
  have sz : Observation p c s q b m _ _ _ := size (b := b) (pos := g.pos 16 43) spec h.vector
  have cap : Observation p c s q b m _ _ _ := capacity (b := b) (pos := g.pos 16 60) spec h.vector
  rw [pair.size] at sz
  rw [pair.capacity] at cap
  unfold copyTest
  rw [← cost]
  intro γ curr i k vs R w Φ
  exact either (pos := g.pos 16 9) (either (pos := g.pos 16 9) (either (pos := g.pos 16 9) (check (row := 16) spec h (by unfold Fits; decide) fit)
    (binary (i := value .bool (g.pos 16 43)) sz (number (pos := g.pos 16 55) (n := 2) (by unfold Fits; decide)) rfl rfl getterOutside
      (by intros; contradiction) eqInt))
    (binary (i := value .bool (g.pos 16 60)) cap (number (pos := g.pos 16 76) (n := 2) (by unfold Fits; decide)) rfl rfl getterOutside
      (by intros; contradiction) eqInt)) (saved (row := 16) (col := 81) spec h view)

theorem moved (spec : Spec p c) (h : Handler g s q x m g.moveCode 71)
    (view : q.Borrow 0 x) (val : x.value = a.x) (ok : Valid g a)
    (cost : b.destroyed = a.afterMove) :
    Observation p c s q b m (moveTest g a) (.num 0) 4 := by
  have fit : Fits b.destroyed := by
    have := ok.prefixSize; rw [cost]; unfold Input.afterMove Input.afterCopy Fits; omega
  have read : Observation p c s q b m _ _ _ := field (b := b) (pos := g.pos 26 63) (idx := g.pos 26 68) spec h.vector view
    (by unfold Fits; decide)
  rw [val] at read
  unfold moveTest
  rw [← cost]
  intro γ curr i k vs R w Φ
  exact either (either (check spec h (by unfold Fits; decide) fit) (saved spec h view))
    (binary (i := value .bool (g.pos 26 63)) read (number (pos := g.pos 26 80) ok.fits.1) rfl rfl rfl (by intros; contradiction) eqInt)

theorem result (spec : Spec p c) (ok : Valid g a) (name : m.lookup g.vector = .ok (.loc s.loc))
    (contents : q.contents = [a.x,a.y,a.last]) :
    Observation p c s q b m (answer g row) (.num a.answer) 6 := by
  obtain ⟨u,hx,vx⟩ := readAt (q := q) (j := 0) (n := a.x) (by rw [contents]; rfl)
  obtain ⟨v,hy,vy⟩ := readAt (q := q) (j := 1) (n := a.y) (by rw [contents]; rfl)
  obtain ⟨w,hz,vz⟩ := readAt (q := q) (j := 2) (n := a.last) (by rw [contents]; rfl)
  have left : Observation p c s q b m _ _ _ := field (b := b) (pos := g.pos row 10) (idx := g.pos row 15) spec name hx
    (by unfold Fits; decide)
  have mid : Observation p c s q b m _ _ _ := field (b := b) (pos := g.pos row 30) (idx := g.pos row 35) spec name hy
    (by unfold Fits; decide)
  have right : Observation p c s q b m _ _ _ := field (b := b) (pos := g.pos row 46) (idx := g.pos row 51) spec name hz
    (by unfold Fits; decide)
  rw [vx] at left; rw [vy] at mid; rw [vz] at right
  intro γ curr i k vs R w Φ
  obtain ⟨_,_,prod,sum,final⟩ := ok.fits
  exact binary (i := value .int (g.pos row 10)) (binary (i := value .int (g.pos row 10)) left
    (binary (i := value .int (g.pos row 26)) (number (pos := g.pos row 26) (n := 2) (by unfold Fits; decide)) mid rfl rfl rfl
    (by intros; contradiction) (mul prod)) rfl rfl rfl (by intros; contradiction)
      (plus sum)) right rfl rfl rfl (by intros; contradiction) (plus final)

end Observation
end Theseus.Library.Mini.Caller
