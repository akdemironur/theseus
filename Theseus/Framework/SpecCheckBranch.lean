import Theseus.Framework.SpecCheck
import Theseus.Run

/-! Bounded positive witness search. An exhausted probe carries no
    negative conclusion about this run or any other scheduling choice. -/
namespace Theseus.Framework.SpecCheck
variable {I O : Type}

def saw (site : String) (b : Bool) : State → Bool
  | .live (.choose i _ _ :: _) (v :: _) _ =>
    i.atLoc == site && match truth v with | .ok result => result == b | _ => false
  | _ => false

def probe (p : Program) (site : String) (b : Bool) : Nat → State → Bool
  | 0, _ => false
  | n + 1, st => saw site b st || ((step p st).any fun t => probe p site b n t.2)

private theorem sound {p : Program} {site : String} {b : Bool} {n : Nat} {st : State}
    (h : probe p site b n st = true) : ∃ t, Reaches p .all st t ∧ saw site b t = true := by
  induction n generalizing st with
  | zero => contradiction
  | succ _ ih =>
    rw [probe,Bool.or_eq_true] at h
    rcases h with now|later
    · exact ⟨_,.refl,now⟩
    cases eq : step p st with
    | none => simp [eq] at later
    | some t =>
      rw [eq] at later
      obtain ⟨u,path,test⟩ := ih (st := t.2) later
      exact ⟨u,.cons (step_sound eq) path,test⟩

theorem sourceTook (s : Source I O) (b : Bool) (n : Nat)
    (h : probe s.program s.site b n (initial s.program) = true) : s.Took b := by
  obtain ⟨st,path,test⟩ := sound h
  unfold saw at test
  split at test
  · rename_i i yes no k v vs m
    obtain ⟨site,operand⟩ := Bool.and_eq_true_iff.mp test
    cases eq : truth v with
    | error e => simp [eq] at operand
    | ok answer =>
      have answerEq : answer = b := by simpa [eq] using operand
      subst answer
      refine ⟨i,yes,no,k,v,vs,m,eq_of_beq site,eq,path,?_⟩
      cases b
      · exact .choose (.negative eq)
      · exact .choose (.positive eq)
  · contradiction

end Theseus.Framework.SpecCheck
