import Theseus.Framework.DiscoverSpace

/-! Congruence proposals for affine changes across all loop paths.
The ordinary loop rule must prove each one on entry and preservation. -/
namespace Theseus.Framework.Buffer.Discovery
open Linear

/-- For a local with a parameter-only initializer, take the gcd of all
coefficients and biases of its pathwise changes. Any nontrivial modulus
preserves the initial residue. An unknown change excludes that local. -/
def Space.residues (s : Space) : List (Form × Nat) := Id.run do
  let init := s.images s.plan.locals
  let paths := s.plan.paths.map fun p => s.images p.values
  let mut out := []
  for j in [2:s.ids.length] do
    let axis := s.axis j
    let some start := axis.subst init | continue
    if (start.coeffs.drop 2).any (· != 0) then continue
    let some after := paths.mapM (axis.subst ·) | continue
    let mut modulus := 0
    for image in after do
      let delta := image.minus axis
      modulus := (delta.bias :: delta.coeffs).foldl (fun g x => Nat.gcd g x.natAbs) modulus
      if modulus == 1 then break
    if modulus > 1 then out := (axis.minus start, modulus) :: out
  return out.reverse

end Theseus.Framework.Buffer.Discovery
