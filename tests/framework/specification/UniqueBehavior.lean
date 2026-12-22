import OwnedCorrect
import OwnedTotal

/-! A nonempty family of actual paths derived from a complete execution tree.
The named observations are the integer result and disposal of the acquired token. -/
namespace TransferCheck
open Theseus AllocationTrace Framework.SpecCheck

theorem Cover.Tree.realized {p : Program} {test : Cover.Test} {s : State} {seen : List Event}
    (full : Cover.Tree p test s seen) :
    ∃ w o, Projection p .all s w (.final o) := by
  induction full with
  | done => exact ⟨[],_,.refl⟩
  | live progress _ ih =>
    obtain ⟨t,step⟩ := progress
    obtain ⟨w,o,path⟩ := ih t step
    exact ⟨_,o,.cons step path⟩

def OutcomeLaw (p : Program) (r : Reply) : Prop :=
  ∀ {w : List Event} {o : Outcome}, Projection p .all (initial p) w (.final o) →
    o = .normal r.code ∧ events r w

theorem observedReply {s : Source Input Reply} {r : Reply} {test : Cover.Test}
    (startBound : s.bound start) (hist : s.history = events) (result : s.result = Reply.code)
    (full : Cover.Tree s.program test (initial s.program) [])
    (law : OutcomeLaw s.program r) (i : Input) (legal : transfer.Legal i) (y : Reply) :
    s.Actual i y ↔ y = r := by
  obtain rfl := legalStart legal
  constructor
  · rintro ⟨_,w,how,path⟩
    obtain ⟨value,⟨b,word⟩⟩ := law path
    have code : y.code = r.code := by simpa [result] using value
    rw [hist] at how
    obtain ⟨a,other⟩ := how
    have status : y.reclaimed = r.reclaimed := by
      cases hy : y.reclaimed <;> cases hr : r.reclaimed <;> try rfl
      · simp [word,hr,hy] at other
      · simp [word,hr,hy] at other
    cases y
    cases r
    simp only at code status
    cases code
    cases status
    rfl
  · rintro rfl
    obtain ⟨w,o,path⟩ := full.realized
    obtain ⟨rfl,ok⟩ := law path
    refine ⟨startBound,w,?_,?_⟩
    · rw [hist]
      exact ok
    · rw [result]
      exact path

theorem originalReply (i : Input) (legal : transfer.Legal i) (y : Reply) :
    source.Actual i y ↔ y = done := by
  refine observedReply (s := source) (r := done) Library.Unique.entryA rfl rfl closed ?_ i legal y
  intro w o path
  obtain ⟨rfl,j,_,rfl⟩ := allHistories path
  exact ⟨rfl, j, rfl⟩

end TransferCheck
