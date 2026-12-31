import Theseus.Behavior

namespace Theseus.Grouping

def call (name : String) (a b : Nat) : State :=
  .live [.invoke ⟨.int,.prvalue,name⟩ name [0,1]]
    [.num (Int.ofNat b), .num (Int.ofNat a)] {}

/-- The C++ function supplies an exact nonnegative numerator. A local
    quantizer may choose either neighboring code, including at every tie.
    Only a legal normal execution can justify an output. -/
def Allowed (p : Program) (name : String) (scale a b c : Nat) : Prop :=
  c ≤ scale ∧ ∃ z : Int, Reaches p .all (call name a b) (.final (.normal z)) ∧
    0 ≤ z ∧ (c = z.toNat / scale ∨ c = (z.toNat + scale - 1) / scale)

/-- Level i is the common code for all binary trees with i+1 identical
    leaves. Every possible root split must agree. The same binary operation
    is shared across all tree sizes. No symmetry or monotonicity is assumed. -/
def Possible (p : Program) (name : String) (scale seed length : Nat) : Prop :=
  seed ≤ scale ∧ ∃ mix : Nat → Nat → Nat, ∃ level : Nat → Nat, level 0 = seed ∧
    ∀ i j : Nat, i + j + 1 < length →
      mix (level i) (level j) = level (i+j+1) ∧
      Allowed p name scale (level i) (level j) (level (i+j+1))

/-- A single local rounding table, valid on the entire code space and
    associative on every ordered triple of valid codes. -/
def HasAssociative (p : Program) (name : String) (scale : Nat) : Prop :=
  ∃ mix : Nat → Nat → Nat,
    (∀ a b, a ≤ scale → b ≤ scale → Allowed p name scale a b (mix a b)) ∧
    ∀ a b c, a ≤ scale → b ≤ scale → c ≤ scale →
      mix (mix a b) c = mix a (mix b c)

end Theseus.Grouping
