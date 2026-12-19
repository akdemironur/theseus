import Theseus.Framework.Expired

namespace Theseus.Framework.ScalarMember
open Logic Logic.Indexed Library.Method Library.OneField
variable {m : Memory} {s : Site} {t ty : Ty} {v : Value}
  {q : Option Nat} {arr : Bool} {n j : Nat}

def result (m : Memory) (s : Site) (t : Ty) (v : Value) (q : Option Nat) :=
  retired (padded (dropped (ending m s) q) 1) s t v

theorem Live.excludes (h : Live m s t v) (release : Disposable m arr ty n q)
    (owner : owns s j) : q ≠ some j := by
  intro eq
  obtain ⟨b,a,_⟩ := release j eq
  rcases owner with rfl|rfl
  · cases Option.some.inj (Option.some.inj (h.header.symm.trans a.present))
    cases a.storage
  · cases Option.some.inj (Option.some.inj (h.cell.present.symm.trans a.present))
    cases a.storage

theorem Live.retained (h : Live m s t v) (release : Disposable m arr ty n q) :
    Disposable (ending m s) arr ty n q := by
  apply release.transport
  intro j eq _
  have ne : s.root ≠ j := fun e => h.excludes release (.inl e.symm) eq
  simp [ending,Library.OneField.replace,ne]

theorem prior (lt : j < m.blocks.size) (ne : q ≠ some j) :
    (padded (dropped (ending m s) q) 1).blocks[j]? = (ending m s).blocks[j]? := by
  have lt' : j < (dropped (ending m s) q).blocks.size := by
    simp [dropped_size,ending,Library.OneField.replace,lt]
  exact (Object.holes_at lt' 1).trans (dropped_other _ ne)

theorem Live.discharge (h : Live m s t v) (release : Disposable m arr ty n q) :
    Expired m (result m s t v q) 1 (fun j => owns s j ∨ q = some j) := by
  let pre := padded (dropped (ending m s) q) 1
  have base : (dropped (ending m s) q).blocks.size = m.blocks.size := by
    simp [dropped_size,ending,Library.OneField.replace]
  have count : pre.blocks.size = m.blocks.size + 1 := by simp [pre,padded,Object.holes_size,base]
  have size : (result m s t v q).blocks.size = m.blocks.size + 1 := by
    change (retired pre s t v).blocks.size = _
    simp [retired,Library.OneField.replace,count]
  have lower := h.size
  have before := h.before
  have frame : ∀ j, ¬owns s j → (result m s t v q).blocks[j]? = pre.blocks[j]? := by
    intro j ne
    have left : s.root ≠ j := fun e => ne (.inl e.symm)
    have right : s.member ≠ j := fun e => ne (.inr e.symm)
    change (retired pre s t v).blocks[j]? = _
    simp [retired,Library.OneField.replace,left,right]
  refine ⟨?_,size,?_,?_,?_⟩
  · cases q <;> rfl
  · rintro j (owner|eq)
    · change (retired pre s t v).blocks[j]? = _
      rcases owner with rfl|rfl
      · simp [retired,Library.OneField.replace,count,Ne.symm (Nat.ne_of_lt before),
          show s.root < m.blocks.size + 1 by omega]
      · simp [retired,Library.OneField.replace,count,show s.member < m.blocks.size + 1 by omega]
    · obtain ⟨_,a,_⟩ := release j eq
      have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
      rw [frame j (fun owned => h.excludes release owned eq)]
      exact (Object.holes_at (base.symm ▸ lt) 1).trans ((h.retained release).expired eq)
  · intro j lo hi
    rw [frame j (by unfold owns; omega)]
    exact (Changes.holes (dropped (ending m s) q) 1 (fun _ => False)).retired j
      (base.symm ▸ lo) (by change j < pre.blocks.size; omega)
  · intro j lt ne
    have diff : s.root ≠ j := fun eq => ne (.inl (.inl eq.symm))
    rw [frame j (fun own => ne (.inl own))]
    exact (prior lt (s := s) (fun eq => ne (.inr eq))).trans
      (by simp [ending,Library.OneField.replace,diff])

theorem finalizer {p : Program} (d : Definition p) (h : Live m s t v)
    (release : Disposable m arr ty n q) {ss : List Stmt}
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record s.cls),false⟩],.void,.seq [.block ss],true⟩)
    (named : d.key.isEmpty = false) (scalar : Memory.scalarElement t = true)
    (room : m.blocks.size + 1 ≤ 2^31)
    (body : MethodBody d s.cls s.loc .none .none ss (ending m s) (dropped (ending m s) q) .unit 1) :
    Dispose p d.key (.loc s.loc) m (result m s t v q) [.entered ⟨s.loc,0,d.key⟩] := by
  apply dispose d h shape named scalar room body
  · exact (prior (Nat.lt_trans h.before h.size) (h.excludes release (.inl rfl))).trans
      h.enter.direct.present
  · exact (prior h.size (h.excludes release (.inr rfl))).trans h.enter.cell.present

end Theseus.Framework.ScalarMember
