import Theseus.Library.Unique.Reset
import Theseus.Library.OneField

/-! Enter the explicit destructor exactly once. Its body runs with a
destroying class object and a live pointer field. On normal return only
the scalar target and private receiver have expired. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

namespace Destructor

def ending (s : Site) := {s.header with phase := Phase.destroying}

def during (m : Memory) (s : Site) :=
  {m with blocks := m.blocks.setIfInBounds s.root (some (ending s))}

def after (m : Memory) (s : Site) (q : Point) :=
  Method.padded (dispose (during m s) q) 1

variable {m : Memory} {s : Site} {p : Program} {q : Point} {k : Code} {vs : Stack} {j : Nat}

theorem header (l : Layout m s) : (during m s).blocks[s.root]? = some (some (ending s)) := by
  have lt := (Array.getElem?_eq_some_iff.mp l.header).choose
  simp [during,lt]

theorem size (m : Memory) (s : Site) : (during m s).blocks.size = m.blocks.size := by
  simp [during]

theorem active (l : Layout m s) : Active (during m s) s .destroying := by
  refine ⟨.inr rfl,?_⟩
  simp [Memory.element,Memory.storageAt,Site.loc,l.nz,header l,ending,Site.header]

theorem retained (h : Ready m s q) : Target (during m s) q := by
  refine h.target.transport ?_
  intro j eq _
  have ne : s.root ≠ j := fun e => h.not_owned _ (.inl e.symm) eq
  simp [during,ne]

private theorem inside (h : Ready m s q) :
    Inside (localMem s .none (during m s)) s q .destroying := by
  have field : Slot (during m s) s.field (s.image q) 0 (.ptr .int) .live (ptr q) :=
    h.cell.transport (by simp [during,Site.field,Nat.ne_of_lt h.layout.before]) h.runtime
  have lt : s.root < (during m s).blocks.size := by
    rw [size]
    exact Nat.lt_trans h.layout.before h.layout.bound
  refine ⟨⟨.inr rfl,?_⟩,Method.slot field,Method.receiver trivial (by rw [size]; exact h.nz)⟩
  have root : (localMem s .none (during m s)).blocks[s.root]? = some (some (ending s)) :=
    (Method.prior lt).trans (header h.layout)
  unfold Site.loc at root
  simp [Memory.element,Memory.storageAt,Site.loc,h.layout.nz,root,ending,Site.header]

def single (s : Site) : OneField.Site := ⟨cls,s.id,"d0",s.root,s.member⟩

private theorem first (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.exec Source.destroy.body :: .endCall dtorName .void :: .barrier :: OneField.tail (single s) k)
        vs (Method.frame cls s.loc .none (during m s))) [.entered ⟨s.loc,0,dtorName⟩] := by
  exact OneField.enter (s := single s) (body := Source.destroy.body) (name := dtorName)
    (Source.destroy_def link) rfl h.layout.nz h.layout.header h.runtime room

theorem run (link : Header.Linked library p) (h : Ready m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s q))
      [.entered ⟨s.loc,0,dtorName⟩] := by
  have step : Exec p (Source.dispose "25:27" "25:34") (localMem s .none (during m s))
      (localMem s .none (dispose (during m s) q)) := by
    rw [← (retained h).dispose_local]
    exact Exec.discard ((retained h).inside.delete ((inside h).read "25:34"))
  refine (first link h room).trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine (step _ _).trans ((finish_void (fn := dtorName) (by decide)).trans ?_)
  exact Segment.one rfl rfl

/-! End the member's lifetime then retire both storage blocks with the
enclosing object. The caller sees the named destructor entry exactly once. -/

def ended (s : Site) (q : Point) := {s.image q with phase := Phase.ended}

def finishMember (m : Memory) (s : Site) (q : Point) :=
  {m with blocks := m.blocks.setIfInBounds s.member (some (ended s q))}

def clear (m : Memory) (s : Site) := Dynamic.released (Dynamic.released m s.root) s.member

theorem after_size (m : Memory) (s : Site) (q : Point) :
    (after m s q).blocks.size = m.blocks.size + 1 := by
  simp [after,Method.padded,Object.holes_size,dispose_size,size]

theorem after_old (lt : j < m.blocks.size) (diff : q ≠ some j) :
    (after m s q).blocks[j]? = (during m s).blocks[j]? := by
  have bound : j < (dispose (during m s) q).blocks.size := by rwa [dispose_size,size]
  exact (Object.holes_at bound 1).trans (dispose_other _ diff)

theorem after_root (h : Ready m s q) :
    (after m s q).blocks[s.root]? = some (some (ending s)) :=
  (after_old (Nat.lt_trans h.layout.before h.layout.bound)
    (h.not_owned _ (.inl rfl))).trans (header h.layout)

theorem after_field (h : Ready m s q) :
    (after m s q).blocks[s.member]? = some (some (s.image q)) := by
  rw [after_old h.layout.bound (h.not_owned _ (.inr rfl))]
  simp only [during,Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.layout.before)]
  exact h.cell.present

private theorem teardown (l : Layout m s) {cur : Memory}
    (root : cur.blocks[s.root]? = some (some (ending s)))
    (field : cur.blocks[s.member]? = some (some (s.image q))) :
    To p (.live (.destroyMembers (.loc s.loc) :: k) vs cur)
      (.live k vs (clear (finishMember cur s q) s)) := by
  exact OneField.teardown (s := single s) (t := .ptr .int) (v := ptr q)
    l.before root field rfl

theorem end_path (h : Ready m s q) :
    To p (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (after m s q))
      (.live k vs (clear (finishMember (after m s q) s q) s)) :=
  (teardown h.layout (after_root h) (after_field h)).trans barrier

theorem end_post (h : Ready m s q) :
    Destroyed s q m (clear (finishMember (after m s q) s q) s) := by
  let before := finishMember (after m s q) s q
  have lt := h.layout.bound
  have le := h.layout.before
  have old : ∀ j, ¬ s.ownsBlock j → (clear before s).blocks[j]? = (after m s q).blocks[j]? := by
    intro j ne
    have a : s.root ≠ j := fun e => ne (.inl e.symm)
    have b : s.member ≠ j := fun e => ne (.inr e.symm)
    simp [clear,before,finishMember,Dynamic.released,a,b]
  have scopes : (clear before s).scopes = m.scopes := by cases q <;> rfl
  have rt : (clear before s).constantFloor = none := by
    simpa [Memory.constantFloor,scopes] using h.runtime
  refine ⟨scopes,rt,?_,?_,?_,?_⟩
  · simp [clear,Dynamic.released,finishMember,after_size]
  · rw [old _ (by unfold Site.ownsBlock; omega)]
    simp only [after,Method.padded,Object.holes,Array.getElem?_push,dispose_size,size,↓reduceIte]
  · rintro j (own|target)
    · rcases own with rfl|rfl
      · simp [clear,Dynamic.released,finishMember,after_size,Ne.symm (Nat.ne_of_lt le),
          show s.root < m.blocks.size + 1 by omega]
      · simp [clear,Dynamic.released,finishMember,after_size,show s.member < m.blocks.size + 1 by omega]
    · subst q
      obtain ⟨_,a,_⟩ := h.target
      have bound : j < (dispose (during m s) (some j)).blocks.size := by
        rw [dispose_size,size]
        exact (Array.getElem?_eq_some_iff.mp a.present).choose
      rw [old j (h.layout.outside h.target)]
      exact (Object.holes_at bound 1).trans ((retained h).disposed rfl)
  · intro j bound ne
    have diff : s.root ≠ j := fun eq => ne (.inl (.inl eq.symm))
    rw [old j (fun own => ne (.inl own)),after_old bound (fun eq => ne (.inr eq))]
    simp [during,diff]

end Destructor

theorem destroy {m : Memory} {s : Site} {p : Program} {q : Point} {k : Code} {vs : Stack}
    (link : Header.Linked library p) (h : Ready m s q) (room : m.blocks.size + 1 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy dtorName (.loc s.loc) :: k) vs m)
      (.live k vs out) [.entered ⟨s.loc,0,dtorName⟩] ∧ Destroyed s q m out :=
  ⟨_,(Destructor.run link h room).trans (Destructor.end_path h),Destructor.end_post h⟩

end Theseus.Library.Unique
