import Theseus.Framework.Dialogue

/-! Lift effectful expressions through !, short-circuit || and checks
    against pure scalar expressions. Inequality checks require both
    evaluation orders and evidence excluding other decompositions. -/
noncomputable section
namespace Theseus.Framework.Dialogue
open Logic Logic.Indexed
variable {α β : Type} {p : Program} {d : Protocol α β} {x y z : α}
  {e f : Expr} {a b : Nat} {v : Int}

theorem Read.negate (run : Read p d x e (.num 1) y a) {i : Info} :
    Read p d x (.unary i "!" false e) (.num 0) y a := by
  intro γ m k vs live phase room hist post R next
  let tail := Instr.unary i "!" false :: k
  have start : To p (.live (.eval (.unary i "!" false e) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine run γ m tail vs live (fun _ _ => phase _ _) room hist post R ?_
  intro out ev active step
  have negate : To p (.live tail (.num 1 :: vs) out) (.live k (.num 0 :: vs) out) :=
    Segment.one rfl rfl
  exact negate.wp (next out ev active step)

theorem Read.disjoin (l : Read p d x e (.num 0) y a)
    (r : Read p d y f (.num 0) z b) {i : Info} :
    Read p d x (.binary i "||" e f) (.num 0) z (a+b) := by
  intro γ m k vs live phase room hist post R next
  let tail := Instr.choose i [.push (.num 1)] [.eval f] :: k
  have start : To p (.live (.eval (.binary i "||" e f) :: k) vs m)
      (.live (.eval e :: tail) vs m) := Segment.one rfl rfl
  apply start.wp
  refine l γ m tail vs live (fun _ _ => phase _ _) (by omega) hist post R ?_
  intro mid ev active step
  have take : To p (.live tail (.num 0 :: vs) mid) (.live (.eval f :: k) vs mid) :=
    Segment.one rfl rfl
  apply take.wp
  refine r γ mid k vs active phase (by rw [step.size]; omega) _ post R ?_
  intro out events active' step'
  rw [List.append_assoc]
  exact next out (ev ++ events) active' (step.trans step')

theorem Read.unequal (l : Read p d x e (.num v) y a)
    (r : ∀ m, Eval p f m (.num v) m) {i : Info}
    (ordinary : binaryCode i "!=" e f = [.eval e,.eval f,.binary i "!=" false])
    (flat : callTree? (.binary i "!=" e f) = none)
    (scalar : Scalar.region? p i "!=" e f = none) :
    Read p d x (.binary i "!=" e f) (.num 0) y a := by
  intro γ m k vs live phase room hist post R next
  have finish : ∀ (out : Memory) (rev : Bool),
      To p (.live (.binary i "!=" rev :: k) (.num v :: .num v :: vs) out)
        (.live k (.num 0 :: vs) out) := by
    intro out rev
    have ok : binaryOp out i.ty "!=" (.num v) (.num v) = .ok (out,.num 0) := by
      change Except.ok (out,boolean (v != v)) = _
      simp [boolean]
    refine Segment.one ?_ rfl
    change [applyBinary i "!=" rev k (.num v :: .num v :: vs) out] = _
    cases rev <;> simp [applyBinary,operands,ok]
  apply wp_next
  intro u h
  have noEvent : ∀ u, RollbackTrace.observe
      (.live (.eval (.binary i "!=" e f) :: k) vs m) u = [] := fun _ => rfl
  rw [noEvent,List.append_nil]
  cases h with
  | binary plan =>
    rw [← plan_iff.mp plan,ordinary]
    refine l γ m (.eval f :: .binary i "!=" false :: k) vs live (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (r out _ _).wp
    apply (finish out false).wp
    exact next out ev active step
  | rightFirst =>
    apply (r m _ _).wp
    refine l γ m (.binary i "!=" true :: k) _ live (fun _ _ => phase _ _) room _ post R ?_
    intro out ev active step
    apply (finish out true).wp
    exact next out ev active step
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [flat] at ht; contradiction
  | scalarOrder _ reg _ =>
    have eq := Scalar.region_iff.mpr reg
    rw [scalar] at eq
    contradiction

end Theseus.Framework.Dialogue
