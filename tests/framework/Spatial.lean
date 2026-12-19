import Theseus.Framework.SpatialMode
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable (P Q R S : Assertion) (γ : GName) (a b : Addr) (i g : Nat) (n : Int) (xs : List Int)

example : R ∗ (P ∗ Q) ⊢ P ∗ (R ∗ Q) := by cpp_spatial
example : Take iprop(R ∗ P ∗ Q) iprop(Q ∗ R) P := by cpp_spatial
example (h : a = b) : integer γ a g n ∗ Q ⊢ ∃ x, ⌜x = n⌝ ∗ Q ∗ integer γ b g x := by cpp_spatial
example (h : xs[i]? = some n) : Take iprop(R ∗ slice γ a g xs)
    (integer γ (advance a i) g n)
    iprop((∀ y : Int, integer γ (advance a i) g y -∗ slice γ a g (xs.set i y)) ∗ R) := by
  cpp_spatial [@slice.focus]

example (h : P ⊢ R) : P ∗ Q ⊢ Q ∗ R := by cpp_spatial [h]
example (_h : Q ⊢ P) (_k : P ⊢ Q) (r : P ⊢ R) : P ⊢ R := by
  fail_if_success cpp_spatial [_h,_k]
  exact r

example [Persistent P] : P ∗ Q ⊢ P ∗ Q ∗ P := by cpp_spatial

example : (∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x) ∗ Q ⊢ Q ∗ integer γ a g n := by cpp_spatial
example : (∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x) ⊢ integer γ a g n := by cpp_spatial
example : ⌜n < 3⌝ ⊢ ⌜n + 1 < 4⌝ := by cpp_spatial

variable (p : Program) (m : Memory) (l r : Expr) (info : Info) (y : Int)
example (lhs : Eval p l m (.loc a) m) (rhs : Eval p r m (.num y) m) :
    Expression γ p (.binary info "=" l r) m
      iprop(P ∗ cell γ a g .int .live (.num n) ∗ Q)
      (fun e out ev => iprop(Q ∗ ⌜e = .value (.loc a) ∧ m.write (.loc a) (.num y) = .ok out ∧ ev = []⌝ ∗
        cell γ a g .int .live (.num y) ∗ P)) := by
  intro k vs
  apply Take.rule (Expression.assign (t := .int) rhs lhs trivial k vs)
  · cpp_spatial
  · intros
    cpp_spatial


attribute [local cpp_resource] slice.focus

example (hit : xs[i]? = some n) (lhs : Eval p l m (.loc (advance a i)) m)
    (rhs : Eval p r m (.num y) m) :
    Expression γ p (.binary info "=" l r) m
      iprop(P ∗ slice γ a g xs ∗ Q)
      (fun e out ev => iprop(Q ∗ ⌜e = .value (.loc (advance a i)) ∧
        m.write (.loc (advance a i)) (.num y) = .ok out ∧ ev = []⌝ ∗
        slice γ a g (xs.set i y) ∗ P)) := by
  intro k vs
  cpp_frame_step (Expression.assign (t := .int) rhs lhs trivial k vs)

section
variable (j : Nat)

-- Symbolic equality cannot be invented to satisfy a write. A borrow
-- cannot supply an allocation ticket, a later generation or two cells.
example : integer γ a g n ∗ Q ⊢ Q ∗ integer γ a g n := by
  have test : True := by
    fail_if_success
      have : Take (integer γ a g n) (integer γ b g n) iprop(emp) := by cpp_spatial
    fail_if_success
      have : Take (integer γ a g n) (integer γ a (g+1) n) iprop(emp) := by cpp_spatial
    fail_if_success
      have : Take (integer γ a g n) (owner γ a.block (.dynamic false) .int 1) iprop(emp) := by
        cpp_spatial
    fail_if_success
      have : Take (integer γ a g n) (integer γ a g n) (integer γ a g n) := by cpp_spatial
    fail_if_success
      have : integer γ a g n ∗ Q ⊢ Q := by cpp_spatial
    fail_if_success
      have : Take (integer γ a g n) (cell γ a g .int .reserved (.num n)) iprop(emp) := by
        cpp_spatial
    trivial
  cpp_spatial

-- A cyclic registration with a goal that matches the conclusion must
-- still require a source. An arbitrary assertion cannot start the cycle.
example (_f : P ⊢ Q) (_g : Q ⊢ P) : R ⊢ R := by
  fail_if_success
    have : R ⊢ Q := by cpp_spatial [_f, _g]
  cpp_spatial

-- The false joint ownership is impossible even if the payload agrees.
example : integer γ a g n ∗ integer γ a g n ⊢ False := Indexed.exclusive
example (present : m.blocks[a.block]? = some (some block)) (staleGen : block.generation ≠ g) :
    heap γ m ∗ integer γ a g n ⊢ False := wrong_generation present staleGen

end

-- The search bound applies even to a sound noncyclic chain.
example (A : Nat → Assertion) (step : ∀ j, A j ⊢ A (j+1)) : A 0 ⊢ A 8 := by
  fail_if_success
    have : A 0 ⊢ A 9 := by cpp_spatial [step]
  cpp_spatial [step]

-- The manual primitive opens one binder at a time, including when the
-- parent rule is still waiting for an inferred frame.
example : ∃ F, Take iprop((∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x) ∗ Q)
    (integer γ a g n) F ∧ F = Q := by
  apply Exists.intro
  apply And.intro
  · cpp_unpack
    cpp_unpack
    subst_vars
    cpp_gather
  · rfl

example : Take iprop((∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x) ∗ Q)
    (integer γ a g n) Q := by cpp_spatial
example : Take iprop(⌜a = b⌝ ∗ integer γ a g n) (integer γ b g n) iprop(emp) := by cpp_spatial

-- Opening an unrelated package would produce a frame containing its
-- private witness. Search must leave that package intact instead.
example (A : Int → Assertion) : ∃ F,
    Take iprop((∃ x : Int, A x) ∗ (∃ y : Int, ⌜n = y⌝ ∗ integer γ a g y))
      (integer γ a g n) F ∧ F = iprop(∃ x : Int, A x) := by
  apply Exists.intro
  apply And.intro
  · cpp_spatial
  · rfl

example : Take iprop((∃ x : Int, integer γ a g x) ∗ Q)
    iprop(∃ x : Int, integer γ a g x) Q := by
  fail_if_success
    have : Take iprop((∃ x : Int, integer γ a g x) ∗ Q) (integer γ a g n) Q := by cpp_spatial
  fail_if_success
    have : Take iprop((∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x) ∗ Q)
        (integer γ a g n) iprop(emp) := by cpp_spatial
  fail_if_success
    have : Take iprop(∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x)
        (integer γ a g n) (integer γ a g n) := by cpp_spatial
  fail_if_success
    have : Take iprop(∃ x : Int, ⌜x = n⌝ ∗ integer γ a g x)
        (integer γ a (g+1) n) iprop(emp) := by cpp_spatial
  cpp_spatial

example (P A : Int → Assertion) (x y : Int) (h : x = y) :
    Take iprop((∃ v, A v) ∗ P x) (P y) iprop(∃ v, A v) := by cpp_spatial
