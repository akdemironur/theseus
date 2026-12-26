import Theseus.Repairability.Contract
import Theseus.Interface.Execution
import Theseus.StateMatch

/-! Check a concrete body as a witness that the edit contract is inhabited.
The checks below do not inspect any desired output from the test suite. -/
namespace Theseus.Repairability
open Interface

variable {p : Program} {s t : State} {arity fuel : Nat}

/-- A deterministic run of the original continuation identifies one possible
answer. Verify it for every order of the normalized continuation. -/
private def normalize (p : Program) (arity fuel : Nat) (actual normalized : State) : Bool :=
  match run p fuel actual with
  | some (.normal n) => closes p arity n fuel normalized
  | _ => false

private theorem normalize_sound (ok : normalize p arity fuel s t = true) :
    ∀ z, Returns p s z → Returns p t z := by
  unfold normalize at ok
  split at ok <;> try contradiction
  rename_i n result
  intro z good
  obtain ⟨_,reach,final⟩ := run_sound (mode := .all) result
  cases final
  have e := Outcome.normal.inj (onlyFinal reach (complete good))
  exact e ▸ (closes_sound ok).sound

/-- Retired private slots form a suffix of tombstones. The equality check
compares the entire remaining store, stacks and caller continuation. -/
private def matched (p : Program) (arity fuel : Nat) : State → State → Bool
  | s@(.live k _ m), t@(.live l vs mem) =>
    let n := m.blocks.size - mem.blocks.size
    let actual := State.live l vs {mem with blocks := mem.blocks ++ Array.replicate n none}
    k.length == l.length && (StateMatch.check s actual).isSome && normalize p arity fuel s t
  | _,_ => false

private theorem matched_sound (hit : matched p arity fuel s t = true) : ReturnCut p s t := by
  cases s <;> cases t <;> try contradiction
  rename_i k vs m l ws mem
  simp only [matched, Bool.and_eq_true] at hit
  obtain ⟨⟨_,eq⟩,norm⟩ := hit
  refine ⟨l,ws,mem,m.blocks.size - mem.blocks.size,rfl,?_⟩
  dsimp only
  rw [← StateMatch.sound eq]
  exact ⟨.refl, normalize_sound norm⟩

/-- Follow one permitted path inside the patch. A callback must exhibit a
genuine return, never an assumption about what the patch would compute. -/
private def seek (p : Program) (arity : Nat) (t : State) : Nat → State → Bool
  | 0, _ => false
  | n+1, s =>
    if matched p arity n s t then true else
    match step p s with
    | some (_,u) => seek p arity t n u
    | none => false

private theorem seek_sound (hit : seek p arity t fuel s = true) : ReturnCut p s t := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [seek] at hit
    split at hit
    · exact matched_sound (by assumption)
    split at hit <;> try contradiction
    rename_i label u h
    obtain ⟨k,vs,m,extra,rfl,reach,norm⟩ := ih hit
    exact ⟨k,vs,m,extra,rfl,.cons (step_sound h) reach,norm⟩

variable {view : Lens} {policy : Key → Act}

/-- Follow all ordinary caller steps. At a boundary, check the same decision
function for every use of this observation, then continue from its effect. -/
private def active (p : Program) (view : Lens) (policy : Key → Act) (arity : Nat) :
    Nat → State → Bool
  | 0, _ => false
  | n+1, s =>
    match view s with
    | some (key,resume) =>
      match resume (policy key) with
      | some t => seek p arity t n s && active p view policy arity n t
      | none => false
    | none =>
      let next := successors p arity s
      next.2 && next.1.all (active p view policy arity n)

/-- Pass the program after applying the proposed edits. Failure is inconclusive. -/
def inhabited (p : Program) (cases : Cases) (view : Lens) (policy : Key → Act)
    (arity fuel : Nat) : Bool :=
  cases.all fun q => active p view policy arity fuel q.1

theorem inhabited_sound {cases : Cases} {allowed : Act → Prop}
    (legal : ∀ key, allowed (policy key))
    (ok : inhabited p cases view policy arity fuel = true) :
    Admissible p cases view allowed := by
  refine ⟨fun s => ∃ n, active p view policy arity n s = true,
    fun q mem => ⟨fuel,List.all_eq_true.mp ok q mem⟩, ?_, ?_⟩
  · rintro s t ⟨_|n,h⟩ none step
    · contradiction
    simp only [active, none, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨n,h.2 _ (successors_complete _ _ _ _ h.1 step)⟩
  · intro key
    refine ⟨policy key, legal key, ?_⟩
    rintro s resume ⟨_|n,h⟩ call
    · contradiction
    simp only [active,call] at h
    cases eq : resume (policy key) with
    | none => simp [eq] at h
    | some t =>
      simp only [eq, Bool.and_eq_true] at h
      exact ⟨t,rfl,⟨n,h.2⟩,seek_sound h.1⟩

end Theseus.Repairability
