import Theseus.Library.Mini.PrefixCleanup
import Theseus.Library.Mini.CopyExit
import Theseus.Library.Mini.DestroyRules

/-! The pending exception stays allocated throughout destruction of
the temporary. Every completed copy has one destructor entry, in
reverse order, and all its blocks and the table are retired. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

export Prefix (raised cleared)
abbrev Dropped := Prefix.Dropped

theorem Frame.dropTemp (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
        Dropped m out s q t u j b code :=
  Prefix.Frame.dropTemp dropIndex link f room

theorem Frame.unwindFrom (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code := by
  let ex := Catch.object m.blocks.size
  let tail := Instr.expire :: .propagate ex :: rest
  obtain ⟨out,run,done⟩ := f.dropTemp (vs := vs) (k := tail) (code := code) link room
  have leave : To p (.live (.propagate ex :: k) vs (raised m code))
      (.live (.leave :: .propagate ex :: rest) vs (raised m code)) := by
    refine Segment.one ?_ rfl
    change [(dispatch p (.propagate ex) k vs (raised m code)).2] = _
    simp [dispatch,ex,next]
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have order := actions (scope.keep (out := raised m code) rfl)
    (f.slot.transport (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.tmp.runtime)
    (f.tmp.extend prior f.tmp.runtime)
    (by rintro rfl; exact f.outside.2 (.inl (.inl (by simp [Site.owns]))))
  have start : To p (.live (.leave :: .propagate ex :: rest) vs (raised m code))
      (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: tail) vs (raised m code)) := by
    refine Segment.one ?_ rfl
    change [Theseus.State.live (cleanupCode (raised m code) ++ .propagate ex :: rest) vs (raised m code)] = _
    simp [cleanupCode,order,tail]
  exact ⟨out,(leave.trans start).trans run,done⟩

theorem Frame.unwind (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: again :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code :=
  f.unwindFrom (k := again :: k) link room (by simp [nextUnwind,next]) scope code

end Theseus.Library.Mini.Copy
