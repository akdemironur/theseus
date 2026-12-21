import Theseus.Framework.Client

/-! Returning integer-reference operations on a finite public domain.
    A proof runs the entire selected definition in an arbitrary calling
    context. Early returns unwind pending statements and empty scopes.
    The caller owns the canonical live cell before and after the call. -/
namespace Theseus.Framework.Finite
open Logic Logic.Source

variable {p : Program} {name id : String} {n x y z r : Int}
  {tail inner : List Stmt} {s yes no : Stmt} {e l rhs : Expr} {i : Info}

private theorem skipTail (ss : List Stmt) (k : Code) :
    unwind .ret (ss.map Instr.exec ++ .leave :: k) = .leave :: .jump .ret :: k := by
  induction ss with
  | nil => rfl
  | cons s ss ih => exact ih

/-- A caller-supplied slot must have an empty block on top. -/
def Ready (p : Program) (id : String) (n : Int) (ss : List Stmt) (z r : Int) : Prop :=
  ∀ (u : Slot id), (∀ v, (u.atValue v).actions = []) → ∀ k vs,
    To p (.live (ss.map Instr.exec ++ .leave :: k) vs (u.atValue n))
      (.live (.jump .ret :: k) (.num r :: vs) (u.atValue z).leave)

private theorem done {m : Memory} {k : Code} {vs : Stack} (ss : List Stmt)
    (free : m.actions = []) :
    To p (.live (.jump .ret :: (ss.map Instr.exec ++ .leave :: k)) vs m)
      (.live (.jump .ret :: k) vs m.leave) := by
  refine To.step (u := .live (.leave :: .jump .ret :: k) vs m) ?_ rfl (Arguments.leave free)
  change [State.live (unwind .ret (ss.map Instr.exec ++ .leave :: k)) vs m] = _
  rw [skipTail]

theorem Ready.ret (read : Reads p (single id n) e y) (store : n = z) (result : y = r) :
    Ready p id n (.ret (some e) :: tail) z r := by
  subst z r
  intro u free k vs
  exact (Arguments.ret (read _ (u.valid n))).trans (done tail (free n))

theorem Ready.scope (h : Ready p id n inner z r) :
    Ready p id n (.block inner :: tail) z r := by
  intro u free k vs
  refine To.compose Arguments.block ?_
  exact (h u.enter (fun _ => rfl) _ _).trans (done tail (free z))

theorem Ready.update (step : Updates p id n s y) (rest : Ready p id y tail z r) :
    Ready p id n (s :: tail) z r :=
  fun u free k vs => To.compose (step u _ _) (rest u free k vs)

theorem Ready.branch {P : Prop} (test : Test p (single id n) e P)
    (hit : P → Ready p id n (yes :: tail) z r)
    (miss : ¬P → Ready p id n (no :: tail) z r) :
    Ready p id n (.branch e yes no :: tail) z r := by
  classical
  intro u free k vs
  let cont := tail.map Instr.exec ++ .leave :: k
  let choose := Instr.choose e.info [.exec yes] [.exec no]
  refine To.step (u := .live (.eval e :: choose :: cont) vs (u.atValue n)) rfl rfl ?_
  refine To.compose (test _ (u.valid n) (inferInstance : Decidable P) _ _) ?_
  by_cases path : P
  · rw [decide_eq_true path]
    exact To.compose (To.choose (b := true) rfl) (hit path u free k vs)
  · rw [decide_eq_false path]
    exact To.compose (To.choose (b := false) rfl) (miss path u free k vs)

theorem quotient (ty : i.ty = .int) (plan : Ordinary p i "/" l rhs)
    (left : Reads p (single id n) l x) (right : Reads p (single id n) rhs y)
    (nz : y ≠ 0) (fit : Fits (x.tdiv y)) :
    Reads p (single id n) (.binary i "/" l rhs) (x.tdiv y) := by
  refine Reads.checked plan left right ?_
  intro m
  rw [ty]
  change (integerOp .int "/" x y).bind (fun v => Except.ok (m,v)) = _
  simp only [integerOp, beq_iff_eq, nz, ite_false, arithmetic_int fit]
  rfl

theorem remainder (ty : i.ty = .int) (plan : Ordinary p i "%" l rhs)
    (left : Reads p (single id n) l x) (right : Reads p (single id n) rhs y)
    (nz : y ≠ 0) (fit : Fits (x.tdiv y)) :
    Reads p (single id n) (.binary i "%" l rhs) (x.tmod y) := by
  refine Reads.checked plan left right ?_
  intro m
  rw [ty]
  change (integerOp .int "%" x y).bind (fun v => Except.ok (m,v)) = _
  simp only [integerOp, beq_iff_eq, nz, ite_false, arithmetic_int fit]
  rfl

def Direct (p : Program) (name : String) (n z r : Int) : Prop :=
  ∀ {m a b}, HasInt m a b n → Canonical m a n → ∀ i k vs,
    To p (.live (.invoke i (refName name) [0] :: k) (.loc a :: vs) m)
      (.live k (.num r :: vs) (putInt m a b z))

theorem Direct.prove (d : Definition p) (key : d.key = refName name)
    (shape : d.fn = ⟨refName name,[⟨id,.int,true⟩],.int,.block tail,false⟩)
    (free : id ≠ "this") (direct : isVirtual (refName name) = false)
    (body : Ready p id n tail z r) : Direct p name n z r := by
  have lookup := d.found
  rw [key,shape] at lookup
  intro m a b live canon i k vs
  let u : Slot id := ⟨(bindRef m id a).enter,a,b,n,lookup_ref _ _ _,
    live.bindRef id,canon b live⟩
  have steps := body u (fun _ => rfl) (.endCall (refName name) .int :: k) vs
  rw [show u.atValue n = u.mem from u.current] at steps
  refine To.compose (ref_entry lookup free direct live i k vs) ?_
  refine To.compose Arguments.block (To.compose steps ?_)
  refine To.step (u := .live (.leave :: k) (.num r :: vs) (bindRef (putInt m a b z) id a)) rfl rfl ?_
  exact To.leave (m := bindRef (putInt m a b z) id a) rfl

open Iris Iris.BI
local bi (IProp CppGF)

theorem Direct.public (h : Direct p name n z r) : RefSpec p name n z r := by
  intro γ i k vs m a g canon
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,live,rfl⟩
  refine Triple.lift (e := .value (.num r)) (m' := putInt m a b z) (v := [])
    (h live canon i k vs) ?_
  unfold refPost
  iintro H
  imod write_point live z $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,⟨b,live,rfl⟩,rfl⟩

end Theseus.Framework.Finite
