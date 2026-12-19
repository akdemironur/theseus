import Theseus.Logic.GuardLocal
import Theseus.Logic.Arguments

/-! Constructor steps that are independent of class layout. A two-argument
call must account for both evaluation orders. Initializing a scalar field
cannot adopt a class subobject into the rollback trace. -/
namespace Theseus.Library.Initializer
open Logic

variable {p : Program} {m mid out : Memory} {e l r : Expr} {target v x y : Value}
    {t : Ty} {id ctor : String} {i : Info} {k code : Code} {vs stack : Stack}

theorem scalar (arg : Eval p e m v mid) (ty : Memory.scalarElement t = true)
    (simple : ∀ k vs, evalField none ⟨id,t,false⟩ e k vs m =
      .live (.eval e :: .initField e.info none ⟨id,t,false⟩ :: k) vs m)
    (receiver : fieldOwner mid none = .ok target)
    (write : mid.initField target ⟨id,t,false⟩ v = .ok out) :
    Exec p (.fieldInit ⟨id,t,false⟩ e) m out := by
  intro k vs
  let f : Param := ⟨id,t,false⟩
  refine To.step (u := .live (.evalField none f e :: k) vs m) ?_ rfl ?_
  · cases t <;> first | rfl | contradiction
  refine To.step (u := .live (.eval e :: .initField e.info none f :: k) vs m)
    (congrArg (fun s => [s]) (simple k vs)) rfl ?_
  refine (arg _ _).trans (Segment.one ?_ ?_)
  · change [initializeField e.info none ⟨id,t,false⟩ k (v :: vs) mid] = _
    simp [initializeField,pop,checked,receiver,write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · cases v <;> try rfl
    cases t <;> first | rfl | contradiction

theorem two (left : Eval p l m x m) (right : Eval p r m y m)
    (launch : ∀ order args, gather order args = ([x,y],vs) →
      launchCtor p i ctor order k args m false = .live code stack out) :
    To p (.live (.eval (.construct i ctor [l,r]) :: k) vs m) (.live code stack out) := by
  have both : ∀ xs, xs.Perm [l,r].zipIdx →
      To p (.live (ctorCode i ctor xs ++ k) vs m) (.live code stack out) := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(l,0),(r,1)],[(r,1),(l,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · refine (left _ _).trans ((right _ _).trans (Segment.one ?_ rfl))
      exact congrArg (fun s => [s]) (launch [0,1] (y :: x :: vs) rfl)
    · refine (right _ _).trans ((left _ _).trans (Segment.one ?_ rfl))
      exact congrArg (fun s => [s]) (launch [1,0] (x :: y :: vs) rfl)
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro t step
  cases step with
  | construct => exact both _ (.refl _)
  | ctorOrder _ _ perm => exact both _ perm

end Theseus.Library.Initializer
