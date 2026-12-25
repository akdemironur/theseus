import Theseus.Library.Mini.PrefixCleanup
import Theseus.Applications.Growth.Setup
import Theseus.Library.Mini.DestroyRules
import Theseus.Library.ScalarExit

/-! A propagated exception stays allocated while the index and all successfully
constructed objects are retired. No extra action is owed for the failed copy. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

export Prefix (raised cleared)
abbrev Dropped := Prefix.Dropped

theorem Frame.dropTemp (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
        Dropped m out s q t u j b code :=
  Prefix.Frame.dropTemp (fun slot => ScalarExit.destroy ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ slot.nz slot.present) link f room

theorem Frame.unwindFrom (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code := by
  let ex := Catch.object m.blocks.size
  obtain ⟨out,run,done⟩ := f.dropTemp (vs:=vs)
    (k:=.expire :: .propagate ex :: rest) (code:=code) link room
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have present := f.slot.present
  have tmp : (raised m code).blocks[t.root]? = some (some (t.header .live)) :=
    (f.tmp.extend prior f.tmp.runtime).layout.vector.direct.present
  have cursor := (prior _ (Array.getElem?_eq_some_iff.mp present).choose).trans present
  have apart : j ≠ t.root := by
    rintro rfl
    exact f.outside.2 (.inl (.inl (by simp [Site.owns])))
  have order := Framework.Retirement.Pair.order (scope.keep (out:=raised m code) rfl)
    cursor rfl tmp rfl apart
  exact ⟨out,Framework.Retirement.raised order (by simp) next run,done⟩

end Theseus.Applications.Rebuild.Scan
