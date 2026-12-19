import Theseus.Framework.NestedMode
import Theseus.Applications.OwnerBasic

namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework

variable {p : Program} {s d : Site} {q r : Point}

theorem extend (h : Ready m s q) (f : Framework.Extension) : Ready (f.apply m) s q :=
  h.transport (f.runtime _ h.runtime) (fun _ lt _ => f.prior _ _ lt)

theorem releaseIn (link : Header.Linked library p) (h : Ready m s q) :
    FramedEffect p releaseName s.loc [] m (update m s q none) (ptr q) 2 := by
  refine ⟨by simp [update,put],?_⟩
  intro f
  unfold update
  rw [← f.write h.cell]
  exact release link (extend h f)

theorem resetIn (link : Header.Linked library p) (h : Ready m s q) (r : Point) :
    FramedEffect p resetName s.loc [ptr r] m (update (dropped m q) s q r) .unit 2 := by
  refine ⟨by simp [update,put,dropped_size],?_⟩
  intro f
  unfold update
  rw [← f.write (stale h).cell,← f.drop (validTarget h.target)]
  exact replace link (extend h f) r

theorem self (link : Header.Linked library p) (h : Ready m s q) :
    OrdinaryEffect p assignName s.loc [.loc s.loc] m m (.loc s.loc) 1 := by
  cpp_nested_enter link with (pointer h).direct (pointer h).direct
  cpp_nested_resume link

theorem distinct (link : Header.Linked library p) (dst : Ready m s q) (src : Ready m d r)
    (ne : s.root ≠ d.root) (apart : ∀ j, q = some j → r ≠ some j) :
    OrdinaryEffect p assignName s.loc [.loc d.loc] m (transferred m s d q r) (.loc s.loc) 5 := by
  have before := keepSource dst src.layout ne r none
  have after := exchange before (keepTarget src.target src.layout r none) apart
  have give := releaseIn link src
  have take := resetIn link before r
  have finalRoot := (pointer after).direct
  cpp_nested_enter link with (pointer dst).direct (pointer src).direct
  cpp_nested_resume link

end Theseus.Applications.Owner
