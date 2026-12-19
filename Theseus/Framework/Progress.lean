import Theseus.Logic.Rules
import Theseus.Logic.ManyRules

/-! A decreasing while rule over arbitrary continuations. The ghost
state can name a live footprint and an amount of work paid for. The
body may finish exceptionally or resume with any strictly smaller rank. -/
namespace Theseus.Framework.While
open Logic

variable {α : Type} {p : Program} {e : Expr} {body : Stmt} {k : Code} {vs : Stack}
  {x : α} {m : Memory} (I : α → Memory → Prop) (rank : α → Nat)
  (Q : α → Memory → State → Prop)
  (start : I x m)
  (prepend : ∀ a u s t, To p s t → Q a u t → Q a u s)
  (guard : ∀ a u, I a u → Eval p e u (boolean (decide (0 < rank a))) u)
  (step : ∀ a u, I a u → 0 < rank a →
    (∀ b v, I b v → rank b < rank a → Q b v (.live (loopTest e body .skip ++ k) vs v)) →
    Q a u (.live (loopBody e body .skip ++ k) vs u))
  (exit : ∀ a u, I a u → rank a = 0 → Q a u (.live k vs u))

include start prepend guard step exit

theorem atTest : Q x m (.live (loopTest e body .skip ++ k) vs m) := by
  generalize size : rank x = n
  induction n using Nat.strongRecOn generalizing x m with
  | ind n ih =>
    have tested := guard x m start
    by_cases active : 0 < rank x
    · rw [decide_eq_true active] at tested
      refine prepend _ _ _ _ ?_ (step x m start active ?_)
      · exact (tested _ _).trans (To.choose (b:=true) rfl)
      · intro b v inv lt
        exact ih (rank b) (by omega) inv rfl
    · rw [decide_eq_false active] at tested
      refine prepend _ _ _ _ ?_ (exit x m start (by omega))
      exact (tested _ _).trans (To.choose (b:=false) rfl)

theorem prove : Q x m (.live (.exec (.loop e body .skip true) :: k) vs m) :=
  prepend _ _ _ _ (Segment.one rfl rfl) (atTest I rank Q start prepend guard step exit)

end Theseus.Framework.While

namespace Theseus.Framework.While
open Logic
variable {α : Type} {p : Program} {e : Expr} {body : Stmt} {m out : Memory}

theorem again {k : Code} {vs : Stack} {v : Memory} (run : Exec p body m v) :
    To p (.live (loopBody e body .skip ++ k) vs m)
      (.live (loopTest e body .skip ++ k) vs v) := by
  refine (run _ _).trans ?_
  exact To.step (u := .live (.exec .skip :: (loopTest e body .skip ++ k)) vs v)
    rfl rfl (Exec.skip _ _)

/-- Rule for bodies with only a falling exit. The invariant relates the
    logical state to the current store. Each iteration chooses the next
    state, decreasing the rank by any strictly positive amount. -/
theorem total {x : α} (I : α → Memory → Prop) (rank : α → Nat)
    (start : I x m)
    (guard : ∀ a u, I a u → Eval p e u (boolean (decide (0 < rank a))) u)
    (step : ∀ a u, I a u → 0 < rank a →
      ∃ b v, I b v ∧ rank b < rank a ∧ Exec p body u v)
    (exit : ∀ a u, I a u → rank a = 0 → u = out) :
    Exec p (.loop e body .skip true) m out := by
  intro k vs
  apply prove (p := p) (e := e) (body := body) (k := k) (vs := vs) I rank
    (fun _ _ s => To p s (.live k vs out)) start (fun _ _ _ _ path rest => path.trans rest) guard
  · intro a u h pos ih
    obtain ⟨b,v,inv,lt,run⟩ := step a u h pos
    exact (again run).trans (ih b v inv lt)
  · intro a u h zero
    rw [exit a u h zero]
    exact .refl

/-- A loop consuming one item each time. Neither the identity of a node
    nor the representation of the remaining work is fixed by this rule. -/
theorem consume {xs : List α} (I : List α → Memory → Prop) (start : I xs m)
    (guard : ∀ ys u, I ys u → Eval p e u (boolean (!ys.isEmpty)) u)
    (step : ∀ y ys u, I (y::ys) u → ∃ v, I ys v ∧ Exec p body u v)
    (exit : ∀ u, I [] u → u = out) :
    Exec p (.loop e body .skip true) m out := by
  apply total I List.length start
  · intro ys u h
    cases ys with
    | nil => exact guard _ _ h
    | cons y ys => exact guard _ _ h
  · rintro (_|⟨y,ys⟩) u h pos
    · cases pos
    obtain ⟨v,inv,run⟩ := step y ys u h
    exact ⟨ys,v,inv,Nat.lt_succ_self _,run⟩
  · intro ys u h zero
    rw [List.length_eq_zero_iff.mp zero] at h
    exact exit u h
end Theseus.Framework.While
