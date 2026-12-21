import Theseus.Framework.Pure

/-!
Optional internal hints only. The solver enumerates at most 27 weight
vectors in base three, one digit per premise in source order. Zero means
omit the premise. A positive constant slack is determined by the target.
One optional boundary split uses the same derivation under a new binder.

Unsigned normalization visits each term once. It only erases known
modulus multiples, combines unchanged operands by reflexivity, and may
finish with one requested equality and a constant residue check. It
never guesses a narrowing conversion or drops a signed safety question.
Every failed match returns none. Export the successful syntax for replay
in an environment without this module.
-/
namespace Theseus.Framework.Pure.Hints

private def weighted (start : Nat) (code : Nat) (steps : Nat) : Option Linear :=
  (List.range steps).foldl (fun acc i =>
    let k : Nat := code / (3^i) % 3
    let atom := Linear.cite (start+i)
    let next := if k = 1 then atom else .mul k atom
    if k = 0 then acc else some (match acc with
      | none => next
      | some t => .add t next)) none

private def tryLinear (Γ : List Affine) (target : Affine) (branch : Bool)
    (code : Nat) : Option Linear := do
  let candidate ← weighted 0 code Γ.length
  let found ← candidate.run Γ
  let delta := target.d - found.d
  let adjust := fun t => if 0 < delta then Linear.add t (.slack delta) else t
  let result ← if branch then do
      let lifted ← weighted 1 code Γ.length
      pure (.branch target (.cite 0) (.close target (.add (.cite 0) (adjust lifted))))
    else pure (adjust candidate)
  if Linear.check Γ target result then some result else none

def linear (Γ : List Affine) (target : Affine) (branch := false) : Option Linear :=
  if Γ.length ≤ 3 then
    (List.range (3^Γ.length)).findSome? (tryLinear Γ target branch)
  else none

private def combine (op : Modular → Modular → Modular)
    (l r : Term) (x y : Option Modular) : Option Modular :=
  match x, y with
  | none, none => none
  | _, _ => some (op (x.getD (.same l)) (y.getD (.same r)))

private def normalize (w : Bits) : Term → Option Modular
  | .plus l r => combine .add l r (normalize w l) (normalize w r)
  | .minus l r => combine .sub l r (normalize w l) (normalize w r)
  | .wrap d t =>
    if w.modulus ∣ d.modulus then
      let base := Modular.reduce d t
      match normalize w t with
      | none => some base
      | some rest => some (.chain base rest)
    else none
  | _ => none

def modular (w : Bits) (Γ : List Edge) (target : Edge)
    (rewriteAt : Option Nat := none) : Option Modular := do
  guard (Γ.length ≤ 64 ∧ target.1.nodes + target.2.nodes ≤ 128)
  let first ← normalize w target.1
  let result ← match rewriteAt with
    | none => pure first
    | some i => do
      let e ← Γ[i]?
      let .lit a := e.2 | none
      let .lit b := target.2 | none
      pure (.chain first (.chain (.rewrite i) (.literal a b)))
  if Modular.check w Γ target result then some result else none

end Theseus.Framework.Pure.Hints
