import Theseus.Framework.Activation
import Theseus.Logic.Exits
import Theseus.Logic.Start

/-! Follow silent source steps into and out of an effectful initializer.
The callee's full word is exposed to the caller. Its framed permissions
are used to recover live scalar access on either continuation. -/
noncomputable section
namespace Theseus.Framework.Resumption
open Logic Iris Iris.BI
local bi (IProp CppGF)

abbrev Condition := Word → Outcome → Prop

def post (φ : Condition) : Post := fun w o => iprop(⌜φ w o⌝)

def Prove (p : Program) (φ : Condition) : Prop :=
  ∀ γ, initialWorld γ (initial p) ⊢ wp p (initial p) [] (post φ)

theorem verified {p : Program} {Q : Int → Prop} {T : String → Prop}
    (proof : Prove p (fun _ o => allowed Q T o)) : VerifiedMain p Q T :=
  proof

def Begin (p : Program) (s : State) (φ : Condition) : Prop :=
  ∀ γ, world γ {} ⊢ wp p s [] (post φ)

def Complete (p : Program) (s : State) (w : Word) (φ : Condition) : Prop :=
  ∃ n, To p s (.final (.normal n)) ∧ φ w (.normal n)

variable {p : Program} {s t : State} {φ : Condition}
  {γ : GName} {w : Word} {m : Memory} {k : Code} {vs : Stack}
  {a b : Addr} {g h : Nat} {x y : Int}

theorem beginMain {body : Stmt}
    (entry : initial p = .live [.exec body, .endCall "main" .int] [] {})
    (proof : Begin p (.live [.exec body, .endCall "main" .int] [] {}) φ) :
    Prove p φ := by
  unfold Prove
  rw [entry]
  exact proof

theorem Begin.step (path : To p s t) (rest : Begin p t φ) : Begin p s φ :=
  fun γ => To.wp path (rest γ)

theorem Complete.step (path : To p s t) (rest : Complete p t w φ) :
    Complete p s w φ := by
  obtain ⟨n,done,ok⟩ := rest
  exact ⟨n,path.trans done,ok⟩

theorem Complete.done (ok : φ w (.normal x)) :
    Complete p (.final (.normal x)) w φ := ⟨x,.refl,ok⟩

theorem Complete.finish (proof : Complete p s w φ) :
    ⊢ wp p s w (post φ) := by
  obtain ⟨_,path,ok⟩ := proof
  apply To.wp path
  apply wp_end
  unfold post
  iintro -
  ipureintro
  exact ok

theorem recover (rest : ∀ u v, HasInt m a u x → HasInt m b v y → Complete p s w φ) :
    world γ m ∗ point γ a g x ∗ point γ b h y ⊢ wp p s w (post φ) := by
  iintro ⟨W,A,B⟩
  ihave %ha := agreement γ _ a g x $$ [$W $A]
  ihave %hb := agreement γ _ b h y $$ [$W $B]
  obtain ⟨_,first,_⟩ := ha
  obtain ⟨_,second,_⟩ := hb
  iapply Complete.finish (rest _ _ first second)

theorem Complete.branch {e : Expr} {yes no : Stmt} {P : Prop}
    (test : Source.Test p (Source.Access m) e P)
    (onTrue : P → Complete p (.live (.exec yes :: k) vs m) w φ)
    (onFalse : ¬P → Complete p (.live (.exec no :: k) vs m) w φ) :
    Complete p (.live (.exec (.branch e yes no) :: k) vs m) w φ := by
  classical
  by_cases h : P
  · exact (onTrue h).step (Framework.branch test (fun _ => .refl) (fun ne => (ne h).elim))
  · exact (onFalse h).step (Framework.branch test (fun h' => (h h').elim) (fun _ => .refl))

theorem Complete.ret {e : Expr} (read : Source.Reads p (Source.Access m) e x)
    (rest : Complete p (.live (.jump .ret :: k) (.num x :: vs) m) w φ) :
    Complete p (.live (.exec (.ret (some e)) :: k) vs m) w φ :=
  rest.step (Arguments.ret (read m (fun _ _ fact => fact)))

theorem Prove.observed {o : Outcome} (h : Prove p φ)
    (walk : RollbackTrace.Walk p .all (initial p) w (.final o)) : φ w o :=
  closed_post h walk .rfl

end Theseus.Framework.Resumption
