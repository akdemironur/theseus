import Theseus.Explore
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

/-- Propose a cut on the fixed schedule. The certificate must also check
    both exact states, so missing the candidate cannot prove absence. -/
def stopAt (p : Program) (wanted : State → Bool) : Nat → State → State
  | 0, st => st
  | n+1, st =>
    if wanted st then st else
      match step p st with
      | none => st
      | some (_,t) => stopAt p wanted n t

theorem reachesStop (p : Program) (wanted : State → Bool) (n : Nat) (st : State) :
    Reaches p .all st (stopAt p wanted n st) := by
  induction n generalizing st with
  | zero => exact .refl
  | succ n ih =>
    rw [stopAt]
    split
    · exact .refl
    cases h : step p st with
    | none => exact .refl
    | some pair =>
      obtain ⟨label,t⟩ := pair
      exact .cons (step_sound h) (ih t)

def entering (key : String) : State → Bool
  | .live (.exec _ :: .endCall name _ :: _) _ _ => key == name
  | _ => false

theorem reachedSibling (s : Source Int O) (b : Bool) (x : Int) (n : Nat)
    (checked : let entry := stopAt s.program (entering s.selected.key) n (initial s.program)
               s.pending b x entry (stopAt s.program (saw s.site b) n entry)) :
    s.Reached b x :=
  ⟨_,_,reachesStop _ _ _ _,reachesStop _ _ _ _,checked⟩

/-- Check the absence of the indicated edge over the entire explored
    tree. Every expansion must cover all native successors. Running out of
    fuel or hitting the arity limit cannot certify exclusion. -/
def excludes (p : Program) (site : String) (b : Bool) (arity : Nat) : Nat → State → Bool
  | 0 => fun _ => false
  | n+1 => fun st =>
    let next := successors p arity st
    !saw site b st && next.2 && next.1.all (excludes p site b arity n)

theorem excludes_sound {p : Program} {site : String} {b : Bool} {arity n : Nat} {st t : State}
    (checked : excludes p site b arity n st = true) (path : Reaches p .all st t) :
    saw site b t = false := by
  induction n generalizing st with
  | zero => contradiction
  | succ n ih =>
    simp only [excludes, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at checked
    obtain ⟨⟨here,complete⟩,later⟩ := checked
    cases path with
    | refl => exact here
    | cons step rest =>
      exact ih (later _ (successors_complete p arity _ _ complete step)) rest

theorem noEdge (s : Source I O) (b : Bool) (arity n : Nat)
    (checked : excludes s.program s.site b arity n (initial s.program) = true) :
    ¬s.Took b := by
  rintro ⟨i,yes,no,k,v,vs,m,site,operand,path,_⟩
  have missed := excludes_sound checked path
  simp [saw,site,operand] at missed

end Theseus.Framework.SpecCheck
