import Theseus.Framework.LowerProof
import Theseus.MemoryLaws

/-!
Clean controls scheduled exits. It leaves the operand stack unrestricted.
The following intermediate configuration is deliberately constructed by hand.
No claim is made that a scalar source expression can reach it.
-/
namespace Theseus.Framework.Lower.ReflectNegative

def arrayBlock : Block :=
  { storage := .auto, size := 2, ty := some .int, fill := .num 0, cells := ∅ }

def store : Memory :=
  { blocks := #[none, some arrayBlock, some arrayBlock]
    scopes := [{ owned := [2, 1] }] }

def past : Addr := ⟨1, 2⟩
def base : Addr := ⟨2, 0⟩

def source : Config :=
  .live [.cmp "cmp" .eq .left] [.ptr past, .ptr base] store

def answer (b : Bool) : Config := .live [] [boolean b] store

theorem clean : Clean source := by
  change Flat store
  intro s hs
  have h : s = ({ owned := [2, 1] } : Scope) := List.mem_singleton.mp hs
  subst s
  rfl

/-- Two complete allocations have distinct identities. The stack holds the
one-past pointer of the first and the start of the second. -/
theorem unspecified : Memory.UnspecifiedEquality store past base :=
  Memory.unspecifiedEq_iff.mp rfl

/-- The target can take the additional equality transition under all orders. -/
theorem targetTrue (p : Program) : Step p .all source.image (answer true).image := by
  change Step p .all (.live [.binary (boolR "cmp") "==" false] [.ptr past, .ptr base] store)
    (.live [] [boolean ("==" == "==")] store)
  exact .onePastEq rfl (.inl rfl) unspecified

/-- The pending comparison has already fixed the operand order. -/
theorem ordinary :
    binaryOp store .bool "==" (.ptr base) (.ptr past) = .ok (store, boolean false) := rfl

theorem nextFalse (ord : Order) :
    next ord [.cmp "cmp" .eq .left] [.ptr past, .ptr base] store = answer false :=
  congrArg (storeResult "cmp" [] []) ordinary

theorem sourceFalse : Move source (answer false) := by
  rw [← nextFalse .left]
  exact .take .left

theorem targetFalse (p : Program) : Step p .all source.image (answer false).image :=
  (sourceFalse.matches (p := p) clean).1

theorem forced {t : Config} (h : Move source t) : t = answer false := by
  unfold source at h
  cases h with
  | take ord => exact nextFalse ord

theorem distinct : (answer false).image ≠ (answer true).image := by
  intro heq
  have bad : (0 : Int) = 1 := congrArg (fun s : State =>
    match s with
    | .live _ (.num n :: _) _ => n
    | _ => 0) heq
  exact (by decide : (0 : Int) ≠ 1) bad

theorem missing : ¬ ∃ t, Move source t ∧ t.image = (answer true).image := by
  rintro ⟨t, h, heq⟩
  exact distinct ((congrArg Config.image (forced h)).symm.trans heq)

theorem noConverse (p : Program) :
    ¬ ∀ (s : Config) (u : State), Clean s → Step p .all s.image u →
      ∃ t, Move s t ∧ t.image = u :=
  fun reflect => missing (reflect source _ clean (targetTrue p))

#print axioms targetFalse
#print axioms noConverse

end Theseus.Framework.Lower.ReflectNegative
