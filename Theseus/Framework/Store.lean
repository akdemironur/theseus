import Theseus.Framework.Reference
import Theseus.Framework.SpatialMode
import Theseus.Logic.Subscript

/-! Indexed statement rules. A statement is selected from a checked body.
    A successful proof applies at its entry memory, with any continuation
    and stack. A caller must still establish the entry facts. -/
namespace Theseus.Framework
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {m : Memory} {a : Addr} {n g j : Nat}
  {id : String} {i k t : Info} {l r b : Expr} {v w : Value} {y : Int}

structure Position (d : Definition p) where
  index : Nat
  statements : List Stmt
  statement : Stmt
  body : d.fn.body = .block statements
  found : statements[index]? = some statement

def Definition.position (d : Definition p) (index : Nat) : Except (List String) (Position d) :=
  match body : d.fn.body with
  | .block ss =>
    match eq : ss[index]? with
    | some s => .ok ⟨index,ss,s,body,eq⟩
    | none => .error ["statement index out of range",d.key,toString index]
  | _ => .error ["expected a compound statement in",d.key]

/-- The selected statement belongs to the function found in the caller,
    including after header linking. -/
def At (p : Program) (key : String) (index : Nat) (s : Stmt) : Prop :=
  ∃ fn ss, p.funcs.find? (·.name == key) = some fn ∧
    fn.body = .block ss ∧ ss[index]? = some s

theorem Position.atLink {h : Program} {d : Definition h} (pos : Position d)
    (link : Header.Linked h p) : At p d.key pos.index pos.statement :=
  ⟨d.fn, pos.statements, link.function d.found, pos.body, pos.found⟩

def LocalValue (m : Memory) (id : String) (v : Value) : Prop :=
  ∃ a, m.lookup id = .ok (.loc a) ∧ m.load (.loc a) = .ok v

theorem LocalValue.eval (h : LocalValue m id v) :
    Eval p (.cast i "LValueToRValue" (.var k id)) m v m := by
  obtain ⟨_,lookup,load⟩ := h
  exact Eval.cast (Eval.var lookup) (by decide) load

/-- The lvalue proof has access to the physical slot justified by ownership. -/
def Designates (p : Program) (m : Memory) (e : Expr) (a : Addr) : Prop :=
  ∀ b g w, Slot m a b g .int .live w → Eval p e m (.loc a) m

theorem Designates.localVar (lookup : m.lookup id = .ok (.loc a)) :
    Designates p m (.var i id) a :=
  fun _ _ _ _ => Eval.var lookup

theorem Designates.subscript (ptr : Eval p b m (.ptr a) m)
    (idx : Eval p r m (.num j) m) (range : Range m a n) :
    Designates p m (.binary i "[]" b r) (advance a j) := by
  intro block gen value slot
  obtain ⟨other,present,_,scalar,_⟩ := range.allocated
  have same : block = other := Option.some.inj (Option.some.inj (slot.present.symm.trans present))
  exact eval_subscript ptr idx slot (same.symm ▸ scalar)

def Statement (γ : GName) (p : Program) (s : Stmt) (m : Memory)
    (P : Assertion) (Q : Ensures) : Prop :=
  ∀ k vs, Rule γ p (.live (.exec s :: k) vs m) m P k vs Q

theorem Statement.assign (rhs : Eval p r m (.num y) m) (lhs : Designates p m l a) :
    Statement γ p (.eval (.binary i "=" l r)) m (cell γ a g .int .live w)
      (fun e out ev => iprop(⌜e = .fall ∧ m.write (.loc a) (.num y) = .ok out ∧ ev = []⌝ ∗
        integer γ a g y)) := by
  intro tail vs
  apply Rule.inspect agreement
  rintro ⟨block,slot⟩
  have update := eval_assign (i := i) rhs (lhs _ _ _ slot) slot
  refine Rule.lift (exit := .fall) (out := put m a block (.num y))
    (Exec.discard update tail vs) ?_
  iintro H
  imod Indexed.write (w := .num y) slot trivial $$ H with ⟨H,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,slot.write _,rfl⟩

theorem Statement.framedAssign {P F : Assertion} {Q : Ensures}
    (rhs : Eval p r m (.num y) m) (lhs : Designates p m l a)
    (take : Take P (cell γ a g .int .live w) F)
    (post : ∀ e out ev, iprop((⌜e = .fall ∧ m.write (.loc a) (.num y) = .ok out ∧ ev = []⌝ ∗
      integer γ a g y) ∗ F ⊢ Q e out ev)) :
    Statement γ p (.eval (.binary i "=" l r)) m P Q :=
  fun tail vs => Take.rule (Statement.assign rhs lhs tail vs) take post

theorem evalIndex (value : literal i j = .num j) : Eval p (.lit i j) m (.num j) m := by
  rw [← value]
  exact Eval.lit

macro "cpp_place" : tactic =>
  `(tactic| first
    | (apply Designates.localVar; assumption)
    | (apply Designates.subscript
       case ptr => apply LocalValue.eval; assumption
       case idx => first | exact evalIndex rfl | apply LocalValue.eval; assumption
       case range => assumption))

open Lean Meta Elab Tactic in
@[tactic cppStep] def stepStore : Tactic := fun _ => withMainContext do
  let_expr Statement _ _ stmt _ _ _ := ← instantiateMVars (← getMainTarget)
    | throwUnsupportedSyntax
  let statements ← mkListLit (mkConst ``Stmt) [stmt]
  atStatement statements [] do
    evalTactic (← `(tactic| (
      apply Statement.framedAssign
      case' rhs => try first | exact Eval.lit | apply LocalValue.eval; assumption
      case' lhs => try cpp_place
      case' take => try cpp_spatial
      case' post => intro _ _ _; try cpp_spatial)))

end Theseus.Framework
