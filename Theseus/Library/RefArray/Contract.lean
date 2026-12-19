import Theseus.Library.RefArray.Model
import Theseus.Logic.Invocation

/-! Public transition system for a borrowed reference array.
Responses preserve identities, not just equal integer projections.
No operation changes the lifetime of a referent or of a slot. -/
noncomputable section
namespace Theseus
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem Logic.Indexed.Invocation.template1 {γ : GName} {p : Program} {name : String}
    {m : Memory} {P : Assertion} {k : Code} {vs : Stack} {Q : Ensures}
    {i : Info} {e : Expr} {x : Value}
    (invoke : Invocation γ p name [x] m P k vs Q) (arg : Eval p e m x m) :
    Rule γ p (.live (.eval (.specialization i name [e]) :: k) vs m) m P k vs Q := by
  have dispatch : To p (.live (.eval (.specialization i name [e]) :: k) vs m)
      (.live (.eval (.call i name [e]) :: k) vs m) := Segment.one rfl rfl
  intro hist post frame next
  apply dispatch.wp
  apply To.wp Arguments.call1
  apply To.wp (arg _ _)
  exact invoke i [0] (x :: vs) rfl hist post frame next

namespace Library.RefArray

inductive Action where
  | size
  | slot (i : Nat)
  | atRef (i : Nat)
  | exchange
  deriving DecidableEq

def Action.name (d : Template) : Action → String
  | .size => d.sizeFn
  | .slot _ => d.slotFn
  | .atRef _ => d.atFn
  | .exchange => d.exchangeFn

def Action.args (s : Site) : Action → Stack
  | .size => [.ptr s.loc]
  | .slot i | .atRef i => [.ptr s.loc,.num i]
  | .exchange => [.loc s.loc]

def Action.cost : Action → Nat
  | .size => 1
  | .slot _ | .atRef _ => 2
  | .exchange => 9

def Action.writes (s : Site) : Action → Nat → Prop
  | .exchange => s.writes
  | _ => fun _ => False

theorem Action.only_slots {s : Site} {a : Action} {j : Nat} :
    a.writes s j → s.writes j := by cases a <;> simp [writes]

variable {α : Type}

inductive Transition (s : Site) (E : Element α) :
    List α → Action → Value → List α → Prop where
  | size {xs} : Transition s E xs .size (.num xs.length) xs
  | slot {xs i} (bound : i < xs.length) : Transition s E xs (.slot i) (.loc (s.addr i)) xs
  | atRef {xs i x} (index : xs[i]? = some x) : Transition s E xs (.atRef i) (.loc (E.loc x)) xs
  | exchange {x xs y} : Transition s E (ends x xs y) .exchange .unit (ends y xs x)

structure View (α : Type) where
  live : Memory → Template → Site → Prop
  own : GName → Site → Element α → List α → Assertion
  address : ∀ {m d s}, live m d s → m.address (.loc s.loc) = .ok (.ptr s.loc)
  runtime : ∀ {m d s}, live m d s → m.constantFloor = none
  preserve : ∀ {m d s out n}, live m d s → Changes m out n s.writes → live out d s

def post (V : View α) (γ : GName) (m : Memory) (d : Template) (s : Site)
    (E : Element α) (a : Action) (v : Value) (ys : List α) : Ensures :=
  fun e out ev => iprop(⌜e = .value v ∧ ev = [] ∧ Changes m out a.cost (a.writes s) ∧
    V.live out d s ∧ Handles out d s E ys⌝ ∗ V.own γ s E ys)

structure Spec (p : Program) (d : Template) (V : View α) (E : Element α) : Prop where
  type : d.toTypeName = E.name
  invoke : ∀ {γ m s k vs xs a v ys}, Transition s E xs a v ys →
    V.live m d s → Handles m d s E xs → Object.Ordinary k →
    m.blocks.size + a.cost ≤ 2^31 →
    Invocation γ p (a.name d) (a.args s) m (V.own γ s E xs) k vs (post V γ m d s E a v ys)

variable {V : View α} {E : Element α} {p : Program} {s : Site} {m : Memory}
  {d : Template} {γ : GName} {k : Code} {vs : Stack} {i : Info} {e r : Expr}
  {x y : α} {xs ys : List α} {a : Action} {v : Value} {j : Nat}

theorem Transition.length (t : Transition s E xs a v ys) : ys.length = xs.length := by
  cases t <;> simp [ends]

theorem Transition.permutation (t : Transition s E xs a v ys) : ys.Perm xs := by
  cases t with
  | exchange =>
    unfold ends
    exact (List.perm_middle.cons _).trans
      ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons _))
  | _ => exact List.Perm.refl _

theorem Spec.exchange (spec : Spec p d V E) (h : V.live m d s)
    (ok : Handles m d s E (ends x xs y)) (phase : Object.Ordinary k)
    (room : m.blocks.size + 9 ≤ 2^31) (arg : Eval p e m (.loc s.loc) m) :
    Rule γ p (.live (.eval (.specialization i d.exchangeFn [e]) :: k) vs m)
      m (V.own γ s E (ends x xs y)) k vs (post V γ m d s E .exchange .unit (ends y xs x)) :=
  (spec.invoke .exchange h ok phase room).template1 arg

theorem Spec.access (spec : Spec p d V E) (h : V.live m d s)
    (ok : Handles m d s E xs) (idx : xs[j]? = some x) (phase : Object.Ordinary k)
    (room : m.blocks.size + 2 ≤ 2^31) (self : Eval p e m (.ptr s.loc) m)
    (arg : Eval p r m (.num j) m) :
    Rule γ p (.live (.eval (.call i d.atFn [e,r]) :: k) vs m) m (V.own γ s E xs) k vs
      (post V γ m d s E (.atRef j) (.loc (E.loc x)) xs) :=
  (spec.invoke (.atRef idx) h ok phase room).unary self arg

end Library.RefArray
end Theseus
