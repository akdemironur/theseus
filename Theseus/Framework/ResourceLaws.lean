import Theseus.Framework.Spatial
import Theseus.Logic.Changes

/-! Local resource laws for indexed steps. A choice of output model is
    scoped to its own exit. The logical frame and the physical write set
    have different proofs. No predicate is registered by this module. -/
noncomputable section
namespace Theseus.Framework
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Take

variable {P Q F G H : Assertion} {α β : Type} {A : α → Assertion}
  {B C : β → Assertion} {f : α → β}

/-- The requested resource and the exact remainder are fixed outside
    the existential eliminator, including when they contain metavariables. -/
theorem openFixed (pack : Take P iprop(∃ x, A x) G)
    (body : ∀ x, Take iprop(A x ∗ G) Q F) : Take P Q F :=
  pack.use (existsLeft body)

/-- The two return obligations remain separate resources. The caller
    may change the inner and intermediate models before returning them. -/
theorem exposeThrough (x : α)
    (outer : P ⊢ Q ∗ ∀ b, B b -∗ C b)
    (inner : Q ⊢ A x ∗ ∀ a, A a -∗ B (f a)) :
    Take P (A x) iprop((∀ b, B b -∗ C b) ∗ (∀ a, A a -∗ B (f a))) := by
  unfold Take
  iintro H
  ihave ⟨U,V⟩ := outer $$ H
  ihave ⟨X,Y⟩ := inner $$ U
  iframe

/-- Remove both wands before searching the remainder for the argument.
    The output of the inner implication is exactly the input to the outer. -/
theorem restoreThrough (x : α)
    (outer : Take P iprop(∀ b, B b -∗ C b) G)
    (inner : Take G iprop(∀ a, A a -∗ B (f a)) H)
    (arg : Take H (A x) F) : Take P (C (f x)) F :=
  restore (f x) rfl outer (restore x rfl inner arg)

theorem closeThrough (x : α) :
    A x ∗ ((∀ b, B b -∗ C b) ∗ (∀ a, A a -∗ B (f a))) ⊢ C (f x) :=
  (restoreThrough (A := A) (B := B) (C := C) (f := f) x
    (right _ (first (self _) _)) (last _ (self _)) (self _)).finish

end Take

/-- Input and output models need not have the same type. A law can
    describe different output models, charges and words on the same exit.
    Its use requires a proof for the actual machine step below. -/
structure ResourceLaw (I O : Type) where
  input : I → Assertion
  ready : I → Memory → Prop
  accepts : I → Exit → O → Prop
  output : O → Assertion
  valid : O → Memory → Prop
  transition : I → Memory → Exit → O → Memory → Prop
  events : I → Exit → O → Word
  slots : I → Exit → O → Nat
  writes : I → Exit → O → Nat → Prop

namespace ResourceLaw

variable {I O B : Type} {L : ResourceLaw I O} {x : I} {γ : GName}
  {p : Program} {st : State} {k : Code} {vs : Stack} {m : Memory}
  {P F : Assertion} {R : Ensures}

structure Effect (L : ResourceLaw I O) (x : I) (m : Memory)
    (e : Exit) (out : Memory) (word : Word) (y : O) : Prop where
  possible : L.accepts x e y
  after : L.valid y out
  step : L.transition x m e y out
  observed : word = L.events x e y
  paid : out.blocks.size = m.blocks.size + L.slots x e y
  same : ∀ j, j < m.blocks.size → ¬L.writes x e y j → out.blocks[j]? = m.blocks[j]?

def post (L : ResourceLaw I O) (x : I) (m : Memory) : Ensures :=
  fun e out w => iprop(∃ y, ⌜L.Effect x m e out w y⌝ ∗ L.output y)

/-- Checking the input uses the indexed heap together with the extracted
    resources. The step may then rely on that fact at this very store. -/
structure Checked (L : ResourceLaw I O) (x : I) (γ : GName) (p : Program)
    (st : State) (m : Memory) (k : Code) (vs : Stack) : Prop where
  check : heap γ m ∗ L.input x ⊢ ⌜L.ready x m⌝
  step : L.ready x m → Rule γ p st m (L.input x) k vs (L.post x m)

namespace Checked

theorem rule (law : L.Checked x γ p st m k vs) :
    Rule γ p st m (L.input x) k vs (L.post x m) :=
  Rule.inspect law.check law.step

/-- Preserve the unused assertions on *every* return to the caller,
    including a pending return or a propagating exception. -/
theorem framed (law : L.Checked x γ p st m k vs) (take : Take P (L.input x) F) :
    Rule γ p st m P k vs (fun e t w => iprop(L.post x m e t w ∗ F)) :=
  Take.rule law.rule take (fun _ _ _ => .rfl)

theorem keep (law : L.Checked x γ p st m k vs) [Persistent (L.input x)]
    (take : Take P (L.input x) F) :
    Rule γ p st m P k vs (fun e t w => iprop(L.post x m e t w ∗ L.input x ∗ F)) :=
  law.framed take.repeatable

/-- The conclusion, including the caller's resume rule, is fixed
    before opening the existential output model. -/
theorem close (law : L.Checked x γ p st m k vs) (take : Take P (L.input x) F)
    (finish : ∀ e t w y, L.Effect x m e t w y → iprop(L.output y ∗ F ⊢ R e t w)) :
    Rule γ p st m P k vs R := by
  apply Take.rule law.rule take
  intro e t w
  exact Take.existsLeft (fun y => sep_assoc.mp.trans (Take.pureLeft (finish e t w y)))

theorem restore (law : L.Checked x γ p st m k vs)
    {mid whole : B → Assertion} {f : O → B}
    (take : Take P (L.input x)
      iprop((∀ b, mid b -∗ whole b) ∗ (∀ y, L.output y -∗ mid (f y))))
    (finish : ∀ e t w y, L.Effect x m e t w y → iprop(whole (f y) ⊢ R e t w)) :
    Rule γ p st m P k vs R :=
  law.close take fun e t w y effect =>
    (Take.closeThrough (A := L.output) (B := mid) (C := whole) (f := f) y).trans
      (finish e t w y effect)

end Checked

/-- Concrete modes for a live integer store. Address and generation
    are rigid. Only the payload changes. -/
def store (γ : GName) (a : Addr) (g : Nat) (v : Int) : ResourceLaw Int Int where
  input := integer γ a g
  ready := fun n m => ∃ b, Slot m a b g .int .live (.num n)
  accepts := fun _ e y => e = .value (.loc a) ∧ y = v
  output := integer γ a g
  valid := fun y out => ∃ b, Slot out a b g .int .live (.num y)
  transition := fun _ m _ y out => m.write (.loc a) (.num y) = .ok out
  events := fun _ _ _ => []
  slots := fun _ _ _ => 0
  writes := fun _ _ _ j => a.block = j

variable {a : Addr} {g : Nat} {n v : Int} {l r : Expr} {i : Info}

theorem storeChecked (rhs : Eval p r m (.num v) m) (lhs : Eval p l m (.loc a) m) :
    (store γ a g v).Checked n γ p (.live (.eval (.binary i "=" l r) :: k) vs m) m k vs := by
  refine ⟨agreement,?_⟩
  rintro ⟨b,slot⟩
  apply Rule.consequence (Expression.assign (γ := γ) (g := g) (t := .int) (w := .num n)
    (i := i) rhs lhs trivial k vs) (.rfl)
  intro e out w
  iintro ⟨%done,X⟩
  obtain ⟨rfl,write,rfl⟩ := done
  have eq := Except.ok.inj ((slot.write (.num v)).symm.trans write)
  subst out
  have changes := Changes.write (W := fun j => a.block = j) slot (.num v) rfl
  unfold post
  iapply exists_intro v
  simp only [store,integer]
  iframe X
  ipureintro
  exact ⟨⟨rfl,rfl⟩,⟨_,slot.after trivial⟩,slot.write _,rfl,changes.size,changes.same⟩

theorem storeThrough (rhs : Eval p r m (.num v) m) (lhs : Eval p l m (.loc a) m)
    {mid whole : B → Assertion} {f : Int → B}
    (take : Take P (integer γ a g n)
      iprop((∀ b, mid b -∗ whole b) ∗ (∀ y, integer γ a g y -∗ mid (f y)))) :
    Expression γ p (.binary i "=" l r) m P
      (fun e out w => iprop(⌜e = .value (.loc a) ∧ m.write (.loc a) (.num v) = .ok out ∧
        w = []⌝ ∗ whole (f v))) := by
  intro k vs
  apply Checked.restore (storeChecked (γ := γ) (g := g) (n := n) (i := i) rhs lhs)
    (mid := mid) (whole := whole) (f := f) take
  intro e out w y h
  obtain ⟨exit,rfl⟩ := h.possible
  exact sep_intro_emp_valid_left (pure_intro ⟨exit,h.step,h.observed⟩) .rfl

end ResourceLaw
end Theseus.Framework
