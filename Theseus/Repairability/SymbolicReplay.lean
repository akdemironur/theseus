import Theseus.Repairability.Checker
import Theseus.Logic.Int

/-! Necessary return values for signed integer continuations. Under a
    successful replacement, an overflowing step would contradict the
    required normal termination. This permits symbolic arithmetic with
    mathematical integers at those steps, retaining actual machine steps
    for all other instructions. -/
namespace Theseus.Repairability
open Logic

def signedExpr (op : String) (a b : Int) : Option Int :=
  if op = "+" then some (a+b) else if op = "-" then some (a-b) else
  if op = "*" then some (a*b) else none

def signedStep : State → Option State
  | .live (.binary i op rev :: k) (.num x :: .num y :: vs) m =>
    if i.ty = .int then
      (signedExpr op (if rev then x else y) (if rev then y else x)).map
        (fun n => .live k (.num n :: vs) m)
    else none
  | _ => none

variable {p : Program} {names : List String} {qs : Cases}
  {view : Lens} {allowed : Act → Prop} {s t : State} {z : Int}

private theorem signedOp (m : Memory) {op : String} {x y n : Int}
    (h : signedExpr op x y = some n) :
    binaryOp m .int op (.num x) (.num y) =
      (arithmetic .int n).bind (fun v => .ok (m,v)) := by
  unfold signedExpr at h
  split at h
  · subst op; cases h; rfl
  split at h
  · subst op; cases h; rfl
  split at h
  · subst op; cases h; rfl
  contradiction

private theorem signedProgress (d : Solution p names qs view allowed)
    (hr : d.R s z) (hv : view s = none) (step : signedStep s = some t) : d.R t z := by
  unfold signedStep at step
  split at step
  · rename_i i op rev k x y vs m
    split at step
    · rename_i ht
      obtain ⟨v,hv',rfl⟩ := Option.map_eq_some_iff.mp step
      have go := d.step hr hv rfl 4 (t := applyBinary i op rev k (.num x :: .num y :: vs) m)
        (List.Mem.head _)
      have eq := signedOp m hv'
      have r : operands rev (.num x) (.num y) =
          (.num (if rev then x else y), .num (if rev then y else x)) :=
        by cases rev <;> rfl
      simp only [applyBinary, r, ht, eq] at go
      by_cases h : Fits v
      · rw [arithmetic_int h] at go
        exact go
      have over : arithmetic .int v = .error (.ub "signed integer overflow") := by
        have b : (v < -2147483648 || v >= 2147483648) = true := by
          unfold Fits at h
          simp only [Bool.or_eq_true,decide_eq_true_eq]
          omega
        simp only [arithmetic, show Ty.int.signed = true from rfl, Bool.true_and,
          show Ty.int.modulus / 2 = 2147483648 from rfl, b, ite_true]
      rw [over] at go
      simp only [Except.bind, checked] at go
      have wrong := d.finish go
      contradiction
    · contradiction
  · contradiction

/-- The usual machine checks every prefix, including any arithmetic before
    the editable call. Only its continuation may use signedProgress. -/
def signedTail (p : Program) (names : List String) (view : Lens) (arity : Nat)
    (s : State) : List Nat → Option Outcome
  | [] => match s with | .final o => some o | _ => none
  | i :: is =>
    match signedStep s with
    | some u =>
      if (view s).isSome || i != 0 then none else signedTail p names view arity u is
    | none => (walk p names view arity s [i]).bind fun t => signedTail p names view arity t is

private theorem signedFinal (d : Solution p names qs view allowed)
    {arity : Nat} {path : List Nat} {o : Outcome} (r : d.R s z)
    (h : signedTail p names view arity s path = some o) : o = .normal z := by
  induction path generalizing s with
  | nil =>
    cases s <;> simp [signedTail] at h
    subst o; exact d.finish r
  | cons i is ih =>
    rw [signedTail] at h
    cases he : signedStep s with
    | some u =>
      cases hv : view s with
      | some => simp [he,hv] at h
      | none =>
        by_cases eq : i = 0
        · exact ih (signedProgress d r hv he) (by simpa [he,hv,eq] using h)
        · simp [he,hv,eq] at h
    | none =>
      simp only [he, Option.bind_eq_some_iff] at h
      obtain ⟨_,prefixRun,tail⟩ := h
      exact ih (d.walk r prefixRun) tail

def symbolicResult (p : Program) (names : List String) (qs : Cases) (view : Lens)
    (arity idx : Nat) (before after : List Nat) (key : Key) (a : Act) :
    Option (Outcome × Int) := do
  let q ← qs[idx]?
  let s ← walk p names view arity q.1 before
  let (k,resume) ← view s
  if k = key then
    let u ← resume a
    let o ← signedTail p names view arity u after
    return (o,q.2)
  else none

theorem equation (d : Solution p names qs view (fun a => a.2 = []))
    {arity : Nat} (idx : Nat) (before after : List Nat) (key : Key) (f : Int → Int)
    (path : ∀ n : Int, symbolicResult p names qs view arity idx before after key (n,[]) =
      some (.normal (f n),z)) : f (d.policy key).1 = z := by
  have h := path (d.policy key).1
  have answer : ((d.policy key).1,([] : List Int)) = d.policy key :=
    Prod.ext rfl (d.legal key).symm
  rw [answer] at h
  simp only [symbolicResult, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨q,hq,s,hs,⟨k,resume⟩,hk,h⟩ := h
  by_cases eq : k = key
  · subst k
    obtain ⟨u,hu,ru⟩ := d.apply (d.walk (d.start q (List.mem_of_getElem? hq)) hs) hk
    simp [hu, Option.bind_eq_some_iff] at h
    obtain ⟨o,finish,rfl,rfl⟩ := h
    exact Outcome.normal.inj (signedFinal d ru finish)
  · simp [eq] at h

end Theseus.Repairability
