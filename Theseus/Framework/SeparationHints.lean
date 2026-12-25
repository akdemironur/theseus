import Theseus.Framework.SeparationPlan

/-! The proposal pass manipulates only occurrence lists and emits
    positional instructions. No stored expression, proof or goal ID. -/
namespace Theseus.Framework.Separation.Hints

inductive Issue where
  | exhausted (missing : Occurrence)
  | absent (missing : Occurrence)
  | mismatch
  deriving Repr, DecidableEq

private def choose (xs : Inventory) : Nat → Inventory → Except Issue (List Nat)
  | _, [] => .ok []
  | 0, r :: _ => .error (.exhausted r)
  | n+1, r :: rs => do
    let i := xs.idxOf r
    if i ≥ xs.length then throw (.absent r)
    return i :: (← choose (xs.eraseIdx i) n rs)

def plan (t : Target) (fuel := 64) : Except Issue Script := do
  let steps ← choose t.source.ids fuel t.requests.ids
  let s : Script := ⟨t.source,steps,t.requests,t.frame⟩
  if valid s t then return s
  throw .mismatch

def inspect (s : Script) : List String :=
  ["source " ++ toString (s.source.ids.map Occurrence.render),
   "delete " ++ toString s.steps,
   "demand " ++ toString (s.requests.ids.map Occurrence.render),
   "remainder " ++ toString (s.frame.ids.map Occurrence.render)]

end Theseus.Framework.Separation.Hints
