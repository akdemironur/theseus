import Theseus.Run
import Theseus.RollbackTrace

/-! Composable fragments of the core relation. An assertion holds at each
source state, including intermediate states inside calls. -/
namespace Theseus.Lifetime
open RollbackTrace

def single : State → Bool
  | .live (.exec (.publish ..) :: _) .. | .live (.resumeScalar .. :: _) .. => false
  | .live (.eval (.binary _ op ..) :: _) .. => !reversible op
  | .live (.eval (.call _ _ args) :: _) .. | .live (.eval (.construct _ _ args) :: _) .. =>
      args.isEmpty
  | .live (.binary _ op _ :: _) .. => op != "==" && op != "!="
  | _ => true

def Single (s : State) := single s = true

inductive Path (p : Program) (good : State → Prop) : State → List Event → State → Prop where
  | refl : Path p good s [] s
  | cons : good s → Step p .fixed s t → Single s → Path p good t w u →
      Path p good s (observe s t ++ w) u

variable {p : Program} {s t u : State} {good next : State → Prop} {v w : List Event}

theorem Path.trans (h : Path p good s v t) (b : Path p good t w u) :
    Path p good s (v ++ w) u := by
  induction h with
  | refl => exact b
  | cons a st d _ ih => rw [List.append_assoc]; exact .cons a st d (ih b)

theorem Path.mono (h : Path p good s v t) (imp : ∀ s, good s → next s) :
    Path p next s v t := by
  induction h with
  | refl => exact .refl
  | cons a st d _ ih => exact .cons (imp _ a) st d ih

theorem Path.one (a : good s) (h : Step p .fixed s t) (d : Single s) :
    Path p good s (observe s t) t := by
  simpa using Path.cons a h d Path.refl

theorem Path.walk (h : Path p good s v t) (mode : Policy) : Walk p mode s v t := by
  induction h with
  | refl => exact .refl
  | cons _ st _ _ ih => exact .cons (step_sound (step_complete st).choose_spec) ih

end Theseus.Lifetime
