import Theseus.Library.ScalarCleanup
import Theseus.Library.Mini.Layout

/-! Applications of the shared member teardown to the four MiniVector
fields after its user destructor and to GrowthPlan's implicit destructor. -/
namespace Theseus.Library.Mini
open Logic ScalarFields

def Site.fields (s : Site) : List ScalarFields.Field :=
  [⟨"d12",s.root+1,0⟩,⟨"d13",s.root+2,8⟩,⟨"d14",s.root+3,16⟩,⟨"d15",s.root+4,20⟩]
def Plan.fields (r : Plan) : List ScalarFields.Field :=
  [⟨"d0",r.root+1,0⟩,⟨"d1",r.root+2,4⟩,⟨"d2",r.root+3,8⟩]

variable {s : Site} {r : Plan} {m : Memory} {p : Program} {k : Code} {vs : Stack}
  {phase : Phase}

theorem Site.in_fields : (· ∈ s.root :: locations s.fields) = s.owns := by
  funext j
  simp [Site.owns,locations,Site.fields]
  omega

theorem Plan.in_fields : (· ∈ r.root :: locations r.fields) = r.owns := by
  funext j
  simp [Plan.owns,locations,Plan.fields]
  omega

theorem VectorLayout.teardown (h : VectorLayout m s phase) :
    ∃ out, To p (.live (.destroyMembers (.loc s.loc) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 s.owns s.owns := by
  have shape : Shape (s.header phase) s.fields := ⟨by simp [Site.header],rfl,rfl,rfl,rfl⟩
  have unique : (s.root :: locations s.fields).Nodup := by simp [locations,Site.fields]
  have live : ∀ f ∈ s.fields, f.Live m s.root := by
    obtain ⟨_,plan⟩ := h.plan
    obtain ⟨_,data⟩ := h.data
    obtain ⟨_,count⟩ := h.count
    obtain ⟨_,capacity⟩ := h.capacity
    intro f mem
    simp only [Site.fields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact .mk (by simp) plan rfl
    · exact .mk (by simp) data rfl
    · exact .mk (by simp) count rfl
    · exact .mk (by simp) capacity rfl
  rw [← Site.in_fields]
  exact ScalarFields.teardown shape h.direct.present h.direct.nz unique live h.direct.runtime

theorem PlanLayout.destroy (h : PlanLayout m r) :
    ∃ out, To p (.live (.destroy "" (.loc r.loc) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 r.owns r.owns := by
  let mid := Method.Direct.during m r.loc (r.header .live)
  have shape : Shape (r.header .destroying) r.fields :=
    ⟨by simp [Plan.header],rfl,rfl,rfl,rfl⟩
  have unique : (r.root :: locations r.fields).Nodup := by simp [locations,Plan.fields]
  have live : ∀ f ∈ r.fields, f.Live mid r.root := by
    obtain ⟨a,left⟩ := h.allocations
    obtain ⟨b,copies⟩ := h.copies
    obtain ⟨c,count⟩ := h.destroyed
    intro f mem
    simp only [Plan.fields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .mk (t := .int) (v := a) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.allocations] using left) rfl
    · exact .mk (t := .int) (v := b) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.copies] using copies) rfl
    · exact .mk (t := .int) (v := c) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.destroyed] using count) rfl
  obtain ⟨out,run,change⟩ := ScalarFields.teardown (root := r.root) (p := p) (k := k) (vs := vs) shape
    h.direct.destroying.present h.direct.nz unique live h.direct.runtime
  rw [Plan.in_fields] at change
  have start := h.direct.during_change (W := r.owns) (by simp [Plan.owns,Plan.loc])
  exact ⟨out,(h.direct.begin_implicit rfl rfl rfl).trans run,
    (start.trans change).mono (fun _ a => a) (fun _ a => .inr a)⟩

end Theseus.Library.Mini
