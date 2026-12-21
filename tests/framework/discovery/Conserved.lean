import Theseus.Framework.DiscoverSpace

/-! Synthetic regression cases for affine elimination. These check candidate
    generation only. Operational proofs still have to establish each fact. -/
namespace Conserved
open Theseus.Framework.Buffer.Discovery Linear Theseus.Framework.Buffer.Mutable.Flow

private abbrev Values := List (String × Val)

private def space (init : Values) (updates : List Values) : Space :=
  Space.ofPlan {
    params := ["p", "n", "k"], ptr := "p", len := "n", arg := some "k"
    locals := init, guard := .op "<" (.var "x") (.var "n")
    paths := updates.map fun values => ⟨[], values, []⟩
    slots := 3 + init.length, ret := none }

/-- Check both directions of one equation up to nonzero scale and order.
    Every emitted form must vanish initially and be unchanged by simultaneous
    substitution on every path. The expected equations all involve x. -/
private def exactly (s : Space) (expected : Form) : Bool :=
  let rows := s.conserved
  rows.length == 2 && rows.all fun f =>
    let x := f.coeffs[2]?.getD 0
    x != 0 && f.mul (expected.coeffs[2]?.getD 0) == expected.mul x &&
    rows.contains (f.mul (-1)) && f.subst (s.images s.plan.locals) == some (s.lit 0) &&
    s.plan.paths.all fun p => f.subst (s.images p.values) == some f

private def init : Values :=
  [("x", .op "+" (.op "*" (.lit 2) (.var "n")) (.lit 3)),
   ("y", .op "-" (.var "k") (.lit 4))]

private def shift (id : String) (k : Int) (byVal : Val := .lit 1) : String × Val :=
  (id, .op "+" (.var id) (.op "*" (.lit k) byVal))

-- 5x + 3y = 10n + 3k + 3. The second path uses the incoming x twice.
private def fixed : Values := [shift "x" 6, shift "y" (-10)]
private def varying : Values :=
  let v := Val.op "+" (.var "x") (.var "k")
  [shift "x" (-9) v, shift "y" 15 v]
private def balance : Form := ⟨[-10, -3, 5, 3], -3⟩

#guard exactly (space init [fixed, varying]) balance
#guard exactly (space init [varying, fixed]) balance
#guard (space init [fixed, [shift "x" 3, shift "y" (-4)]]).conserved.isEmpty
#guard (space init [fixed, [shift "x" 3]]).conserved.isEmpty

-- Neither path alone determines the common equation. Two independent
-- pivots leave z - 2x - 3y = 9 - 4n - 3k.
private def three := init ++ [("z", Val.lit 3)]
private def a : Values := [shift "x" 2, shift "y" 0, shift "z" 4]
private def b : Values := [shift "x" 0, shift "y" (-3), shift "z" (-9)]

#guard exactly (space three [a, b]) ⟨[4, 3, -2, -3, 1], -9⟩
#guard (space three [a, b, [shift "x" 0, shift "y" 0, shift "z" 1]]).conserved.isEmpty

-- An unavailable image excludes only its own coordinate. A stationary
-- coordinate with a non-affine initializer also supplies no equation.
#guard exactly (space three [fixed, varying ++ [shift "z" 0]]) ⟨[-10, -3, 5, 3, 0], -3⟩
#guard exactly (space (init ++ [("z", .read 0 (.lit 0))]) [fixed ++ [shift "z" 0]])
  ⟨[-10, -3, 5, 3, 0], -3⟩

end Conserved
