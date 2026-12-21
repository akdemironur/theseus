import ResidualPrograms
import Theseus.Framework.Normalize

/-! Both implementations expose exactly the same observations. The direct
    path does its own per-site selection and uses no residual table. -/
noncomputable section
namespace ResidualCases
open Theseus Theseus.Framework Theseus.Framework.Residual Theseus.Logic
open InvokeCases Theseus.Library.Queue Iris Iris.BI
local bi (IProp CppGF)

abbrev Procedure := Nat → Code → Stack → Memory → Option (List State)

def Correct (root : Lean.Name) (p : Program) (qs : List Site) (run : Procedure) : Prop :=
  (∀ i k vs m, interpret p qs i k vs m = run i k vs m) ∧
  ∀ (i : Nat) q, qs[i]? = some q → ∃ s, statement p q = some s ∧
    (∃ sig, ∃ a : Occurrence.At p ⟨root,q.path⟩ q.key sig q.position (.stmt s),
      p.funcs.filter (·.name == q.key) = [a.decl.fn]) ∧
    ∀ k vs m, ∃ t, run i k vs m = some [t] ∧
      To p (.live (.exec s :: k) vs m) t ∧
      ∀ (P : Assertion) hist post, (P ⊢ wp p t hist post) →
        P ⊢ wp p (.live (.exec s :: k) vs m) hist post

variable {p : Program} {qs : List Site} {rs : List Row} {root : Lean.Name}

theorem direct (accepted : qs.all (fun q => (selectRow p q).isSome) = true) :
    Correct root p qs (interpret p qs) := by
  refine ⟨fun _ _ _ _ => rfl,?_⟩
  intro i q h
  have ok := List.all_eq_true.mp accepted q (List.mem_of_getElem? h)
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨s,hs,shape⟩ := Option.bind_eq_some_iff.mp hr
  refine ⟨s,hs,selected root hs,?_⟩
  intro k vs m
  obtain ⟨step,path⟩ := transition shape p k vs m
  exact ⟨_,by simp [interpret,h,hs,step],path,fun _ _ _ => path.wp⟩

theorem compiled (ok : specialize p qs = some rs) :
    Correct root p qs (resumeAt rs) := by
  refine ⟨sound ok,?_⟩
  intro i q h
  obtain ⟨s,r,hs,hr,shape⟩ := atSite ok h
  refine ⟨s,hs,selected root hs,?_⟩
  intro k vs m
  exact ⟨r.run k vs m,by simp [resumeAt,hr],(transition shape p k vs m).2,
    fun _ _ _ => applyRow ok h hs hr⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem interpretedErase : Correct ``erase erase eraseSites (interpret erase eraseSites) := by
  cpp_count_terms =>
    exact direct rfl

theorem normalizedErase : Correct ``erase erase eraseSites (interpret erase eraseSites) := by
  cpp_share_terms =>
    exact direct rfl

theorem specializedErase : Correct ``erase erase eraseSites (resumeAt eraseRows) :=
  compiled eraseBuilt

theorem interpretedQueue : Correct ``library library queueSites (interpret library queueSites) := by
  cpp_count_terms =>
    exact direct rfl

theorem normalizedQueue : Correct ``library library queueSites (interpret library queueSites) := by
  cpp_share_terms =>
    exact direct rfl

theorem specializedQueue : Correct ``library library queueSites (resumeAt queueRows) :=
  compiled queueBuilt

end ResidualCases
end
