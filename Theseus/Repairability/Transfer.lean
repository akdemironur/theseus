import Theseus.Repairability.Replace
import Theseus.Successors

/-! Move a chosen C++ step across a body replacement.  Before the first
edited call and between calls, clients replay the original step indices.
A witness needs one legal step, never a proof of complete enumeration. -/
namespace Theseus.Repairability

variable {p : Program} {names : List String} (body : String → Stmt)

private theorem lookup (f : String) :
    (replaceBodies p names body).funcs.find? (·.name == f) =
    (p.funcs.find? (·.name == f)).map (fun fn =>
      { fn with body := if names.contains f then body fn.name else fn.body }) := by
  simp only [replaceBodies]
  induction p.funcs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.name = f
    · simp [h]
    · simp only [List.map_cons, List.find?_cons, beq_eq_false_iff_ne.mpr h, ih]

private theorem method (f : String) :
    isMethod (replaceBodies p names body) f = isMethod p f := by
  unfold isMethod
  rw [lookup]
  cases p.funcs.find? (·.name == f) with
  | none => rfl
  | some fn => cases fn with | mk _ xs _ _ _ => cases xs <;> rfl

private theorem call (i : Info) (f : String) (order : List Nat) (k : Code)
    (vs : Stack) (m : Memory) (same : names.contains f = false) :
    invoke (replaceBodies p names body) i f order k vs m = invoke p i f order k vs m := by
  have eq : (replaceBodies p names body).funcs.find? (·.name == f) =
      p.funcs.find? (·.name == f) := by
    rw [lookup, same]
    cases p.funcs.find? (·.name == f) <;> rfl
  simp only [invoke, method, enterFunction, eq]
  rfl

private theorem scalar {e : Expr} {t : Scalar.Term} (form : Scalar.Form p e t) :
    Scalar.Form (replaceBodies p names body) e t := by
  induction form <;> constructor <;> first | assumption | rw [method]; assumption

private theorem arg (e : Expr) :
    argumentCall (replaceBodies p names body) e = argumentCall p e := by
  fun_induction argumentCall p e <;> simp [argumentCall, method, *]

private theorem chain (slot : Nat) (e : Expr) (tail : List CallStage) :
    callChain (replaceBodies p names body) slot e tail = callChain p slot e tail := by
  fun_induction callChain p slot e tail
  all_goals try rfl
  all_goals simp only [callChain, method, arg, *] <;> simp_all

private theorem nested (tree : CallTree) :
    nestedChains (replaceBodies p names body) tree = nestedChains p tree := by
  simp only [nestedChains, callChains, chain]
  rfl

private theorem localArray {x : Param} {i : Info} {e : Expr} {k : Code} {vs : Stack}
    {m : Memory} {t : State} (init : LocalArray p x i e k vs m t) :
    LocalArray (replaceBodies p names body) x i e k vs m t := by
  cases init with
  | mismatch a b => exact .mismatch a b
  | invalid a => exact .invalid a
  | ready a b c d prep =>
    refine .ready a b c d ?_
    cases prep with
    | scalar a b c => exact .scalar a b c
    | scalarError a b => exact .scalarError a b
    | aggregate a b c => exact .aggregate a b c
    | aggregateError a b => exact .aggregateError a b
    | excess a b => exact .excess a b
    | invalid a b => exact .invalid a b

/-- Decline class-specific operations that may enter a body implicitly and
    calls with dynamically selected receivers. Non-virtual direct calls
    are safe precisely when their target is outside the editable set. -/
def stable (names : List String) : State → Bool
  | .live (.invoke _ f _ :: _) _ _ => !(isVirtual f || names.contains f)
  | .live (.eval (.placeClass ..) :: _) _ _
  | .live (.eval (.endClass ..) :: _) _ _
  | .live (.commitClass .. :: _) _ _
  | .live (.retireClass .. :: _) _ _
  | .live (.finishClass .. :: _) _ _
  | .live (.baseCast .. :: _) _ _
  | .live (.construct .. :: _) _ _
  | .live (.valueConstruct .. :: _) _ _
  | .live (.destroy .. :: _) _ _ => false
  | _ => true

set_option maxHeartbeats 800000 in
theorem transfer {arity : Nat} {s t : State} (ok : stable names s = true)
    (mem : t ∈ (successors p arity s).1) (body : String → Stmt) :
    Step (replaceBodies p names body) .all s t := by
  cases successors_sound _ _ _ _ mem
  case arrayDecl h =>
    apply Step.arrayDecl
    cases h with
    | direct a b => exact .direct a (localArray body b)
    | cleanup h => exact .cleanup (localArray body h)
  case virtualCall h => simp [stable, h] at ok
  case invoke h =>
    simp only [stable, h, Bool.false_or, Bool.not_eq_true'] at ok
    rw [← call body _ _ _ _ _ _ ok]
    exact .invoke h
  case missPublication a b => exact .missPublication a b
  case scalarOrder h reg ready =>
    exact .scalarOrder h ⟨reg.1, scalar body reg.2.1, reg.2.2⟩ ready
  case scalarNext h ready => exact .scalarNext h ready
  case interleave h tree perm => exact .interleave h tree perm
  case nestedOrder h tree split order plan =>
    exact .nestedOrder h tree (by rw [nested]; exact split) order plan
  case rightFirst h r => exact .rightFirst h r
  case callOrder h order =>
    exact .callOrder h ⟨order.1, fun receiver => order.2 (by rw [method] at receiver; exact receiver)⟩
  case onePastEq h eq unspecified => exact .onePastEq h eq unspecified
  all_goals first | contradiction | constructor! <;> assumption

end Theseus.Repairability
