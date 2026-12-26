import Lean
import Theseus.Interface.Evidence

/-! Diagnose a proposed loop invariant before discharging the program goal.
A sample is a logical loop head. No execution or reachability premise is used. -/
namespace Theseus.Induction

variable {X S : Type}

/-- One deterministic iteration at the proof's cut point. The client proves
the link to the selected loop separately. This is not a C++ interpreter. -/
structure Problem (X S : Type) where
  allowed : X → Bool
  start : X → S
  guard : X → S → Bool
  next : X → S → S
  post : X → S → Bool

abbrev Candidate (X S : Type) := X → S → Bool

/-- These are universal obligations, even when discovery tries very few states. -/
structure Valid (p : Problem X S) (inv : Candidate X S) : Prop where
  entry : ∀ x, p.allowed x → inv x (p.start x)
  step : ∀ x s, p.allowed x → inv x s → p.guard x s → inv x (p.next x s)
  exit : ∀ x s, p.allowed x → inv x s → p.guard x s = false → p.post x s

inductive Phase where
  | entry | step | exit
  deriving DecidableEq, Repr

variable (p : Problem X S) (inv : Candidate X S)

/-- Check even states that a concrete run would never visit. A failed step
imposes an implication on a future invariant, not necessarily an exclusion. -/
def failure (x : X) (s : S) : Option Phase :=
  if !p.allowed x then none
  else if !inv x (p.start x) then some .entry
  else if !inv x s then none
  else if p.guard x s then
    if inv x (p.next x s) then none else some .step
  else if p.post x s then none else some .exit

theorem refute (x : X) (s : S) (phase : Phase)
    (bad : failure p inv x s = some phase) : ¬ Valid p inv := by
  intro ok
  unfold failure at bad
  by_cases domain : p.allowed x = true
  · simp [domain, ok.entry x domain] at bad
    by_cases h : inv x s = true
    · cases g : p.guard x s with
      | true => simp [h, g, ok.step x s domain h g] at bad
      | false => simp [h, g, ok.exit x s domain h g] at bad
    · simp [h] at bad
  · simp [domain] at bad

/-- Discovery enumerates supplied states only. No hit says nothing about
the other states, even when all the supplied cases pass. -/
def find? (samples : List (X × S)) : Option (Nat × Phase) :=
  go 0 samples
where
  go (i : Nat) : List (X × S) → Option (Nat × Phase)
    | [] => none
    | (x,s)::rest => match failure p inv x s with
      | none => go (i+1) rest
      | some phase => some (i,phase)

/-- A failed step normally allows two repairs. If the successor already
exits with the wrong answer, admitting it would violate the exit law. -/
def badExit (x : X) (s : S) : Bool :=
  p.allowed x && !p.guard x s && !p.post x s

theorem exclude (x : X) (s : S)
    (bad : badExit p x (if p.guard x s then p.next x s else s)) :
    ∀ replacement, Valid p replacement → replacement x s = false := by
  intro j laws
  simp only [badExit, Bool.and_eq_true, Bool.not_eq_true'] at bad
  obtain ⟨⟨allowed, done⟩, wrong⟩ := bad
  cases holds : j x s with
  | false => rfl
  | true =>
    have kept : j x (if p.guard x s then p.next x s else s) := by
      split
      · exact laws.step _ _ allowed holds (by assumption)
      · exact holds
    have post := laws.exit _ _ allowed kept done
    simp [post] at wrong

open Lean Elab Command

private def phaseSyntax (phase : Phase) : CommandElabM (TSyntax `term) :=
  match phase with
  | .entry => `(Phase.entry)
  | .step => `(Phase.step)
  | .exit => `(Phase.exit)

/-- Report a name only after synchronous elaboration of the certificate. -/
def checkedTheorem (tag : Name) (proof : TSyntax `command) : CommandElabM Json := do
  let name := (← getCurrNamespace) ++ tag
  withScope (fun sc => {sc with opts := Elab.async.set sc.opts false}) do
    elabCommand proof
  let some decl := (← getEnv).checked.get.find? name | throwError "missing invariant theorem"
  let some body := decl.value? (allowOpaque := true) | throwError "missing invariant proof"
  if body.hasSorry || body.hasMVar || decl.type.hasSorry then throwError "invalid invariant witness"
  return toJson name.toString

/-- The search may propose an index and phase. Replay only this witness
in the kernel. Never turn a timeout or an unsuccessful search into a theorem. -/
def diagnose [Inhabited X] [Inhabited S] [ToJson X] [ToJson S]
    (samples : List (X × S)) (tag task candidate cases : Name) : CommandElabM Unit := do
  let common := [("kind", toJson "invariant"), ("candidate", toJson candidate.toString),
    ("problem", toJson task.toString), ("samples", toJson samples.length)]
  let some (i, phase) := find? p inv samples | do
    logInfo (Json.mkObj (("status", toJson "not_refuted") :: common)).compress
    return
  let (x,s) := samples[i]!
  let goal := mkIdent tag
  let spec := mkIdent task
  let prop := mkIdent candidate
  let points := mkIdent cases
  let index := Syntax.mkNumLit (toString i)
  let kind ← phaseSyntax phase
  let point ← `($points[$index]!)
  let negative ← checkedTheorem tag (← `(@[theseus_refutation] theorem $goal : ¬ Valid $spec $prop :=
    refute $spec $prop ($point).1 ($point).2 $kind (by decide +kernel)))
  let (label, fields) := match phase with
    | .entry => ("entry", [("include", toJson (p.start x))])
    | .step => ("step", [("ifIncluded", toJson s), ("mustInclude", toJson (p.next x s))])
    | .exit => ("exit", [])
  let mut constraints := fields
  if phase == .exit || (phase == .step && badExit p x (p.next x s)) then
    let child := tag ++ `exclude
    let repair := mkIdent child
    let exclusion ← checkedTheorem child (← `(theorem $repair :
        ∀ j, Valid $spec j → j ($point).1 ($point).2 = false :=
      exclude $spec ($point).1 ($point).2 (by decide +kernel)))
    constraints := ("exclude", toJson s) :: ("exclusionTheorem", exclusion) :: constraints
  logInfo (Json.mkObj (common ++ [("status", toJson "refuted"), ("phase", toJson label),
    ("theorem", negative), ("input", toJson x), ("sample", toJson i),
    ("constraint", Json.mkObj constraints)])).compress

/-- Put this command in Proof.lean. The normal goals/session protocol
carries the witness in proposals, alongside a still-open App.result. -/
macro "cpp_check_invariant " name:ident " for " task:ident " with " inv:ident
    " on " samples:ident : command =>
  `(run_cmd diagnose $task $inv $samples $(quote name.getId):term $(quote task.getId):term $(quote inv.getId):term $(quote samples.getId):term)

end Theseus.Induction
