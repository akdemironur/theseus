import Theseus.Library.Unique.Destructor

/-! End the member's lifetime then retire both storage blocks with the
enclosing object. The caller sees the named destructor entry exactly once. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

namespace Destructor

def ended (s : Site) (q : Point) := {s.image q with phase := Phase.ended}

def finishMember (m : Memory) (s : Site) (q : Point) :=
  {m with blocks := m.blocks.setIfInBounds s.member (some (ended s q))}

def clear (m : Memory) (s : Site) := Dynamic.released (Dynamic.released m s.root) s.member

variable {m : Memory} {s : Site} {p : Program} {q : Point} {k : Code} {vs : Stack} {j : Nat}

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
  let next := finishMember cur s q
  let tail := Instr.endObject (.loc s.loc) :: k
  have lt := (Array.getElem?_eq_some_iff.mp field).choose
  have own : cur.blocks[s.field.block]? = some (some (s.image q)) := field
  have nz : s.field.block ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt l.before)
  have valid : missingReplacement cur (.loc s.field) = none := by
    simp [missingReplacement,own,Site.image,Site.block]
  have ok : cur.implicitDestruction (.loc s.field) = .ok cur := by
    simp only [Memory.implicitDestruction,Memory.storageAt,own,nz,↓reduceIte,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (.destroy "" (.loc s.field) :: tail) vs cur) ?_ rfl ?_
  · change [State.live (memberCode (.loc s.loc) cur ++ k) vs cur] = _
    simp only [memberCode,Memory.memberActions,Site.loc,root,ending,Site.header,
      Memory.fieldActions,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.filterMap_cons,List.filterMap_nil,Bind.bind,Option.bind,Pure.pure,own]
    rfl
  refine To.step (u := .live (.destroyMembers (.loc s.field) :: tail) vs cur) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc s.field) tail vs cur] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,own]
  refine To.step (u := .live (.endObject (.loc s.field) :: tail) vs cur) ?_ rfl ?_
  · change [State.live (memberCode (.loc s.field) cur ++ tail) vs cur] = _
    simp only [memberCode,Memory.memberActions,own]
    rfl
  refine To.step (u := .live tail vs next) ?_ rfl ?_
  · change [State.live tail vs (cur.finishDestruction (.loc s.field))] = _
    simp only [Memory.finishDestruction,own]
    rfl
  have hdr : next.blocks[s.root]? = some (some (ending s)) := by
    simp [next,finishMember,Ne.symm (Nat.ne_of_lt l.before),root]
  have last : (next.blocks.setIfInBounds s.root none)[s.member]? = some (some (ended s q)) := by
    simp [next,finishMember,Nat.ne_of_lt l.before,lt]
  have len : next.blocks.size = cur.blocks.size := by simp [next,finishMember]
  have depth : ∃ t, next.blocks.size = t+1+1 := by
    have := l.before
    exact ⟨next.blocks.size-2,by omega⟩
  obtain ⟨t,n⟩ := depth
  refine Segment.one ?_ rfl
  change [State.live k vs (next.finishDestruction (.loc s.loc))] = _
  simp only [Memory.finishDestruction,Site.loc,hdr]
  change [State.live k vs ⟨Memory.retire next.blocks.size next.blocks s.root,next.scopes⟩] = _
  rw [n,Memory.retire,hdr]
  change [State.live k vs
    ⟨Memory.retire (t+1) (next.blocks.setIfInBounds s.root none) s.member,next.scopes⟩] = _
  rw [Memory.retire,last]
  rfl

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
