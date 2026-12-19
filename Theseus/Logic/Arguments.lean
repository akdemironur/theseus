import Theseus.Logic.Branches
import Theseus.Logic.Rules

/-! Continuation-polymorphic expression rules. They expose neither the
operand stack layout nor the instruction at which a pure load is taken.
The three-argument rule tracks both effects and source positions. -/

namespace Theseus.Logic
open RollbackTrace

variable {p : Program} {m mid out : Memory} {i : Info} {e l r : Expr} {v : Value}
  {x y z : Int} {a : Addr} {op : String} {id : String}

/-- Post-increment keeps the old argument value on the stack. -/
theorem Eval.postinc (h : Eval p e m (.loc a) mid)
    (ty : i.ty = .int) (writable : mid.modifiable (.loc a) = .ok ())
    (read : mid.load (.loc a) = .ok (.num x)) (bounded : Fits (x+1))
    (store : mid.write (.loc a) (.num (x+1)) = .ok out) :
    Eval p (.unary i "++" true e) m (.num x) out := by
  intro k vs
  refine To.step (u := .live (.eval e :: .unary i "++" true :: k) vs m) rfl rfl ?_
  refine (h _ _).trans (Segment.one ?_ rfl)
  change [applyUnary i "++" true k (.loc a :: vs) mid] = _
  have add : binaryValue mid .int "+" (.num x) (.num 1) = .ok (.num (x+1)) :=
    arithmetic_int bounded
  simp [applyUnary, pop, unaryOp, ty, checked, Bind.bind, Except.bind, writable, read,
    Pure.pure, Except.pure, add, store]

/-- Reversible read-only operands may be evaluated in either order.
Both invocation-based schedulers must be inapplicable. -/
theorem Eval.binary
    (left : Eval p l m (.num x) m) (right : Eval p r m (.num y) m)
    (ordinary : binaryCode i op l r = [.eval l,.eval r,.binary i op false])
    (flat : callTree? (.binary i op l r) = none)
    (scalar : Scalar.region? p i op l r = none)
    (compute : binaryOp m i.ty op (.num x) (.num y) = .ok (m,.num z)) :
    Eval p (.binary i op l r) m (.num z) m := by
  intro k vs
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u hu
  cases hu with
  | binary plan =>
    rw [← plan_iff.mp plan, ordinary]
    refine (left _ _).trans ((right _ _).trans (Segment.one ?_ rfl))
    change [applyBinary i op false k (.num y :: .num x :: vs) m] = _
    simp [applyBinary, operands, compute]
  | rightFirst =>
    refine (right _ _).trans ((left _ _).trans (Segment.one ?_ rfl))
    change [applyBinary i op true k (.num x :: .num y :: vs) m] = _
    simp [applyBinary, operands, compute]
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [flat] at ht; contradiction
  | scalarOrder _ reg _ =>
    have eq := Scalar.region_iff.mpr reg
    rw [scalar] at eq
    contradiction

namespace Arguments

/-- All orders of a unary call contain just the single indexed argument. -/
theorem call1 {p : Program} {i : Info} {fn : String} {a : Expr}
    {k : Code} {vs : Stack} {m : Memory} :
    To p (.live (.eval (.call i fn [a]) :: k) vs m)
      (.live (.eval a :: .invoke i fn [0] :: k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | call => exact .refl
  | callOrder _ order =>
    have mem := mem_permutations_iff.mpr order.1
    change _ ∈ [[(a,0)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .refl

private theorem three {a b c : Expr} {u v w : Value} {k : Code} {vs : Stack}
    {m₀ m₁ m₂ m₃ : Memory}
    (first : Eval p a m₀ u m₁) (second : Eval p b m₁ v m₂) (third : Eval p c m₂ w m₃) :
    To p (.live (.eval a :: .eval b :: .eval c :: k) vs m₀) (.live k (w :: v :: u :: vs) m₃) :=
  (first _ _).trans ((second _ _).trans (third _ _))

/-- The first formal is an unchanged reference argument, the other two
perform the same update. Its position may precede, separate or follow
the updates. The two distinct `gather` results are in declaration order. -/
theorem call3 {ref first second : Expr} {f : String} {k : Code} {vs : Stack}
    {C : State → Prop} {u v w : Value}
    (compose : ∀ s t, To p s t → C t → C s)
    (split : (∀ u, Step p .all (.live (.eval (.call i f [ref,first,second]) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f [ref,first,second]) :: k) vs m))
    (before : Eval p ref m u m) (between : Eval p ref mid u mid) (after : Eval p ref out u out)
    (f₀ : Eval p first m v mid) (s₀ : Eval p second m v mid)
    (f₁ : Eval p first mid w out) (s₁ : Eval p second mid w out)
    (post : ∀ order args,
      gather order args = ([u,v,w], vs) ∨ gather order args = ([u,w,v], vs) →
      C (.live (.invoke i f order :: k) args out)) :
    C (.live (.eval (.call i f [ref,first,second]) :: k) vs m) := by
  have all : ∀ xs, xs.Perm [ref,first,second].zipIdx →
      C (.live (callCode i f xs ++ k) vs m) := by
    intro xs hp
    have mem := mem_permutations_iff.mpr hp
    change xs ∈ [[(ref,0),(first,1),(second,2)],[(first,1),(ref,0),(second,2)],
      [(first,1),(second,2),(ref,0)],[(ref,0),(second,2),(first,1)],
      [(second,2),(ref,0),(first,1)],[(second,2),(first,1),(ref,0)]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact compose _ _ (three before f₀ s₁) (post _ _ (.inl rfl))
    · exact compose _ _ (three f₀ between s₁) (post _ _ (.inl rfl))
    · exact compose _ _ (three f₀ s₁ after) (post _ _ (.inl rfl))
    · exact compose _ _ (three before s₀ f₁) (post _ _ (.inr rfl))
    · exact compose _ _ (three s₀ between f₁) (post _ _ (.inr rfl))
    · exact compose _ _ (three s₀ f₁ after) (post _ _ (.inr rfl))
  apply split
  intro t ht
  cases ht with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

end Arguments

/-- When the first operand is stable across the second, the
continuation receives the original formal order after gathering. -/
theorem Arguments.call2_after {p : Program} {m out : Memory} {i : Info} {f : String}
    {a b : Expr} {x y : Value} {k : Code} {vs : Stack} {C : State → Prop}
    (compose : ∀ s t, To p s t → C t → C s)
    (split : (∀ u, Step p .all (.live (.eval (.call i f [a,b]) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f [a,b]) :: k) vs m))
    (left : Eval p a m x m) (right : Eval p b m y out) (later : Eval p a out x out)
    (post : ∀ order args, gather order args = ([x,y], vs) →
      C (.live (.invoke i f order :: k) args out)) :
    C (.live (.eval (.call i f [a,b]) :: k) vs m) := by
  have all : ∀ xs, xs.Perm [a,b].zipIdx → C (.live (callCode i f xs ++ k) vs m) := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(a,0),(b,1)],[(b,1),(a,0)]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact compose _ _ ((left _ _).trans (right _ _))
        (post [0,1] (y :: x :: vs) rfl)
    · exact compose _ _ ((right _ _).trans (later _ _))
        (post [1,0] (x :: y :: vs) rfl)
  apply split
  intro u step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

theorem Arguments.call2 {p : Program} {m : Memory} {i : Info} {f : String}
    {a b : Expr} {x y : Value} {k : Code} {vs : Stack} {C : State → Prop}
    (compose : ∀ s t, To p s t → C t → C s)
    (split : (∀ u, Step p .all (.live (.eval (.call i f [a,b]) :: k) vs m) u → C u) →
      C (.live (.eval (.call i f [a,b]) :: k) vs m))
    (left : Eval p a m x m) (right : Eval p b m y m)
    (post : ∀ order args, gather order args = ([x,y], vs) →
      C (.live (.invoke i f order :: k) args m)) :
    C (.live (.eval (.call i f [a,b]) :: k) vs m) :=
  Arguments.call2_after compose split left right left post

end Theseus.Logic
