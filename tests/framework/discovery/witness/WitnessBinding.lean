import Theseus.Framework.DiscoverPost

/-! Check the scope of the binder independently of candidate ranking. -/
namespace WitnessBinding
open Lean Meta Theseus Framework.Buffer Framework.Buffer.Discovery

private def allowed (_ : List Int) (_ : Int) := True
private def observation (xs : List Int) (k : Int) : Int := xs.count k

private def forwards : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, v = .num n ∧ n ≤ xs.length ∧ n = xs.count k
private def backwards : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, xs.count k = n ∧ n ≤ xs.length ∧ Value.num n = v

private def affineFirst : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, v = .num n ∧ n = xs.length ∧ xs.count k = n
private def separate : Mutable.Post := fun xs k _ v =>
  (∃ n : Nat, v = .num n) ∧ (∃ n : Nat, n ≤ xs.length ∧ n = xs.count k)
private def shadow : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, v = .num n ∧ ∃ n : Nat, n = xs.count k
private def wrong : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, v = .num (n+1) ∧ n ≤ xs.length ∧ n = xs.count k
private def escape : Mutable.Post := fun xs k a v =>
  ∃ n : Nat, v = .num n ∧ n = xs.count k + a.length ∧
    n = xs.count k + n ∧ n = xs.count k + (match v with | .num z => z.toNat | _ => 1)
private def guarded : Mutable.Post := fun xs k _ v =>
  ∃ n : Nat, v = .num n ∧ (0 < n → n = xs.count k) ∧ (n = xs.count k ∨ n = 0)

run_meta do
  let s := Space.ofPlan { (default : Mutable.Flow.Plan) with len := "n", ret := some (.lit 0) }
  let bounds := (← readQuery s ``allowed ``forwards).result
  unless bounds.length == 1 && bounds == (← readQuery s ``allowed ``backwards).result do
    throwError "lost witness bound or projected a non-linear equation"
  for post in [``forwards, ``backwards, ``affineFirst] do
    let #[f] ← extractReduction post (some s) | throwError "lost result in {post}"
    check f
    if f.hasFVar || f.hasLooseBVars || f.hasMVar || !(← isDefEq f (mkConst ``observation)) then
      throwError "wrong or open observation in {post}"
  for post in [``separate, ``shadow, ``wrong, ``escape, ``guarded] do
    unless (← extractReduction post (some s)).isEmpty do throwError "escaped scope in {post}"
  for post in [``separate, ``wrong] do
    unless (← readQuery s ``allowed post).result.isEmpty do throwError "unbound range in {post}"
  logInfo "checked witness scope and both equation orientations"

end WitnessBinding
