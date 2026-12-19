import Theseus.Library.RefArray.Contract

/-! Sequential refinement uses the imported call forms. Responses stay
on the stack, and a frame can contain the owners of the pointees. The
cumulative bound includes every retired slot in the append-only memory. -/
noncomputable section
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type}

inductive History (s : Site) (E : Element α) :
    List α → List (Action × Value) → List α → Prop where
  | nil {xs} : History s E xs [] xs
  | cons {xs ys zs a v rest} : Transition s E xs a v ys → History s E ys rest zs →
      History s E xs ((a,v)::rest) zs

variable {s : Site} {E : Element α} {xs ys zs : List α} {a : Action} {v : Value}
  {log tail : List (Action × Value)}

theorem History.append (first : History s E xs log ys) (second : History s E ys tail zs) :
    History s E xs (log ++ tail) zs := by
  induction first with
  | nil => exact second
  | cons step _ ih => exact .cons step (ih second)

theorem History.permutation (h : History s E xs log ys) : ys.Perm xs := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons step _ ih => exact ih.trans step.permutation

theorem History.involution (x y : α) (mid : List α) (k : Nat) :
    History s E (ends x mid y) (List.replicate (2*k) (.exchange,.unit)) (ends x mid y) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [Nat.mul_succ,List.replicate_succ,List.replicate_succ]
    exact .cons .exchange (.cons .exchange ih)

namespace Trace

def budget : List (Action × Value) → Nat
  | [] => 0
  | (a,_)::rest => a.cost + budget rest

def replies : List (Action × Value) → Stack → Stack
  | [],vs => vs
  | (_,v)::rest,vs => replies rest (v::vs)

structure Inputs (p : Program) (d : Template) (V : View α) (s : Site) (sc : List Scope) where
  self : Expr
  ref : Expr
  index : Nat → Expr
  info : Action → Info
  receiver : ∀ {m}, V.live m d s → m.scopes = sc → Eval p self m (.ptr s.loc) m
  argument : ∀ {m}, V.live m d s → m.scopes = sc → Eval p ref m (.loc s.loc) m
  literal : ∀ {m j}, V.live m d s → m.scopes = sc → j < d.capacity → Eval p (index j) m (.num j) m

variable {p : Program} {d : Template} {V : View α} {sc : List Scope} {m : Memory}
  {k : Code} {vs : Stack} {γ : GName} {w : Word} {Φ : Post} {R : Assertion}

def Inputs.call (src : Inputs p d V s sc) (a : Action) : Expr :=
  match a with
  | .size => .call (src.info a) d.sizeFn [src.self]
  | .slot j => .call (src.info a) d.slotFn [src.self,src.index j]
  | .atRef j => .call (src.info a) d.atFn [src.self,src.index j]
  | .exchange => .specialization (src.info a) d.exchangeFn [src.ref]

def Inputs.code (src : Inputs p d V s sc) (log : List (Action × Value)) : Code :=
  log.map (fun op => .eval (src.call op.1))

theorem ordinary (src : Inputs p d V s sc) (log : List (Action × Value)) (phase : Object.Ordinary k) :
    Object.Ordinary (src.code log ++ k) := by
  induction log with
  | nil => exact phase
  | cons _ _ ih => exact ih

theorem invoke (spec : Spec p d V E) (src : Inputs p d V s sc)
    (step : Transition s E xs a v ys) (live : V.live m d s) (ok : Handles m d s E xs)
    (scope : m.scopes = sc) (phase : Object.Ordinary k)
    (room : m.blocks.size + a.cost ≤ 2^31) :
    Rule γ p (.live (.eval (src.call a) :: k) vs m) m (V.own γ s E xs) k vs
      (post V γ m d s E a v ys) := by
  have call := spec.invoke (γ := γ) (vs := vs) step live ok phase room
  cases step with
  | size => exact call.nullary (src.receiver live scope)
  | slot bound =>
    exact call.unary (src.receiver live scope)
      (src.literal live scope (ok.length ▸ bound))
  | atRef idx =>
    exact call.unary (src.receiver live scope)
      (src.literal live scope (ok.length ▸ (List.getElem?_eq_some_iff.mp idx).choose))
  | exchange => exact call.template1 (src.argument live scope)

theorem run (spec : Spec p d V E) (src : Inputs p d V s sc)
    (history : History s E xs log ys) (live : V.live m d s) (ok : Handles m d s E xs)
    (scope : m.scopes = sc) (phase : Object.Ordinary k)
    (room : m.blocks.size + budget log ≤ 2^31)
    (next : ∀ out, V.live out d s → Handles out d s E ys → Changes m out (budget log) s.writes →
      iprop(heap γ out ∗ V.own γ s E ys ∗ R ⊢ wp p (.live k (replies log vs) out) w Φ)) :
    heap γ m ∗ V.own γ s E xs ∗ R ⊢ wp p (.live (src.code log ++ k) vs m) w Φ := by
  induction history generalizing m vs with
  | nil => exact next m live ok (.refl m _)
  | @cons xs ys zs a v rest step _ ih =>
    rw [budget] at room
    have rule := invoke (γ := γ) (vs := vs) spec src step live ok scope (ordinary src rest phase)
      (by omega)
    apply rule
    intro e mid ev
    unfold post
    iintro ⟨W,⟨%facts,H⟩,F⟩
    obtain ⟨rfl,rfl,effect,live',valid⟩ := facts
    have tail := ih (m := mid) (vs := v::vs) live' valid (effect.scopes.trans scope)
      (by rw [effect.size]; omega)
      (fun out after final later => next out after final
        ((effect.widen (fun _ => Action.only_slots)).trans later))
    simp only [List.append_nil,resume]
    iapply tail $$ [$W $H $F]

end Trace
end Theseus.Library.RefArray
