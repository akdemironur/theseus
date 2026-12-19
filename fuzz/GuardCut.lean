-- Tail of the generated GuardFamily module. The whole imported body must
-- match guardProgram for each new caller to consume this open contract.
namespace Theseus.Logic
open Guard
def GuardContract (p : Program) : Prop :=
  ∀ γ i order args k vs (c : Caller) n a b,
    gather order args = ([.loc x,.num a,.num b],vs) →
    escapesCleanup ex k = false → Fits n → n < 2147483647 → Fits a → Fits b →
    Call γ p i fn order args (c.mem n) (point γ x c.generation n) k vs
      (attemptPost γ c n a b)

end Theseus.Logic


namespace Theseus.Logic
open RollbackTrace
variable [input : GuardInput]

/-- The caller resumes at the original pending initialization or the
start of exception propagation to that caller. The guard's lifetime
has ended, the old value is readable and no more events remain. -/
def GuardCut (p : Program) (n : Int) (s : State) (o : Outcome) : Prop :=
  ∃ k vs m,
    Walk p .all s [Guard.event] (.live k vs m) ∧
    Walk p .all (.live k vs m) [] (.final o) ∧
    m.load (.loc Guard.x) = .ok (.num n) ∧
    m.blocks[Guard.obj.block]? = some none ∧ m.blocks[Guard.saved.block]? = some none ∧
    ((k = RestoreClient.continuation ∧ vs = [.num (n+1)]) ∨
     (k = .propagate Guard.ex :: RestoreClient.continuation ∧ vs = [] ∧
       m.load Guard.ex.loc = .ok (.num (n+1))))

theorem guardCut {o : Outcome}
    (walk : Walk guardProgram .all (initial guardProgram) [Guard.event] (.final o)) :
    GuardCut guardProgram input.value (initial guardProgram) o := by
  refine restore_via (fun s =>
    Walk guardProgram .all s [Guard.event] (.final o) →
    GuardCut guardProgram input.value s o) ?_ ?_ ?_ walk
  · intro s t seg proceed run
    obtain ⟨head, tail, eq, run'⟩ := seg.factor run
    change [Guard.event] = tail at eq
    subst tail
    obtain ⟨k,vs,m,part,post⟩ := proceed run'
    exact ⟨k,vs,m,head.trans part,post⟩
  · intro i fn args k stack m advance run
    cases run with
    | cons step tail =>
      obtain ⟨k,vs,m,part,post⟩ := advance _ step tail
      exact ⟨k,vs,m,.cons step part,post⟩
  intro order args cases run
  have room : input.value < 2147483647 := by have h := input.bounds; cpp_range
  have zero : Fits 0 := by cpp_range
  have one : Fits 1 := by cpp_range
  rcases cases with h|h
  · obtain ⟨k,vs,m,tail,part,eq,after,read,obj,saved,ex⟩ :=
      Guard.attempt_complete Guard.attempt_machine _ _ _ _ _ _ _ 0 1 h
        RestoreClient.handler_available guardFits room zero one run
    have nil : tail = [] := by simpa using eq.symm
    subst tail
    exact ⟨k,vs,m,part,after,read,obj,saved,.inr ex⟩
  · obtain ⟨k,vs,m,tail,part,eq,after,read,obj,saved,ret⟩ :=
      Guard.attempt_complete Guard.attempt_machine _ _ _ _ _ _ _ 1 0 h
        RestoreClient.handler_available guardFits room one zero run
    have nil : tail = [] := by simpa using eq.symm
    subst tail
    exact ⟨k,vs,m,part,after,read,obj,saved,.inl ret⟩

end Theseus.Logic
