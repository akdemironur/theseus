import Theseus.Framework.LifetimeBoundary
import Theseus.Applications.RecoverLifecycle
import Theseus.Applications.RestoreCleanup
import Theseus.Logic.GuardActions

/-! Generate the two-action plan for the actual Restore protocol. A
    younger scalar is interleaved before the registered nonthrowing guard.
    Its descriptor comes from the current lexical scope. The outer owner
    and stack need not be empty. -/
noncomputable section
namespace BoundaryReplay.Recovery
open Theseus Logic Logic.Guard Framework Framework.LifetimeBoundary
open Framework.LifetimeComposition Iris Iris.BI
local bi (IProp CppGF)

def Protect (c : Caller) : Outside := ⟨fun j => j = 2 ∨ j = 3,c.scopes⟩

def Release (p : Program) : Prop :=
  ∀ c n a b v u, Dispose p dtor (.loc obj) (owed c n a b v u) (destroyed c n a b v u) [event]

variable {p : Program} (proof : Release p) (c : Caller) (n a b : Int) (u : Bool)
  (id : String) (k : Code) (vs : Stack) (γ : GName)

abbrev localBefore := Applications.Restoration.pending c n a b (n+1) u id
abbrev younger := Applications.Restoration.younger
abbrev leaving := Applications.Restoration.suspended n u

theorem scalar : Dispose p "" (.loc younger) (localBefore c n a b u id)
    (owed c n a b (n+1) u) [] := by
  have effect := Dispose.leaf (p := p) (a := younger) (m := localBefore c n a b u id)
    (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)
  cases u <;> exact effect

def first : Plan p (localBefore c n a b u id) (owed c n a b (n+1) u) :=
  .next (scalar c n a b u id) .done

def second : Plan p (owed c n a b (n+1) u) (destroyed c n a b (n+1) u) :=
  .next (proof c n a b (n+1) u) .done

def schedule : Plan p (localBefore c n a b u id) (destroyed c n a b (n+1) u) :=
  (first c n a b u id).append (second proof c n a b u)

include proof in
theorem generated :
    let plan := schedule proof c n a b u id
    (localBefore c n a b u id).actions = plan.jobs ∧ plan.jobs.length = 2 ∧
      plan.history = [event] := by
  cases u <;> exact ⟨rfl,rfl,rfl⟩

def store := iprop(point γ x c.generation (n+1) ∗
  guardOwn γ (owed c n a b (n+1) u) n)

def start : Port :=
  ⟨.leave :: .endCall fn .int :: k,vs,leaving n u,localBefore c n a b u id⟩

def atGuard : Port := ⟨.destroy dtor (.loc obj) :: cleanup k u,resultStack n vs u,
    .fall,owed c n a b (n+1) u⟩

def atExpiry : Port := ⟨cleanup k u,resultStack n vs u,.fall,destroyed c n a b (n+1) u⟩

def destination : Port := ⟨k,vs,resultExit n u,callerOut c n u⟩

def prepared := iprop(point γ younger 0 (n+1) ∗ store c n a b u γ)

include proof in
theorem firstCut :
    Fragment γ p (Protect c) (start c n a b u id k vs) (atGuard c n a b u k vs)
      (prepared c n a b u γ) (store c n a b u γ) [] := by
  let part := first (p := p) c n a b u id
  let guard := second proof c n a b u
  have order := (generated proof c n a b u id).1.trans (part.concatenation guard).1
  have head := part.suspend (pending := guard.jobs) (k := .endCall fn .int :: k) (vs := vs)
    (o := Protect c) (e := leaving n u) (γ := γ)
    (P := prepared c n a b u γ) (Q := store c n a b u γ)
    order
  have keep : Retained (Protect c) (localBefore c n a b u id) (owed c n a b (n+1) u) := by
    refine ⟨⟨[localScope,params],by cases u <;> rfl⟩,⟨[localScope,params],rfl⟩,?_⟩
    intro j hold
    rcases hold with rfl | rfl <;> cases u <;> rfl
  have frame : Preserves (localBefore c n a b u id) (owed c n a b (n+1) u) younger := by
    cases u <;> cpp_preserve
  have change := end_point (γ := γ) (g := 0) (n := n+1) (by cases u <;> rfl) frame
  have step := head keep (by
    unfold prepared
    iintro ⟨W,Y,H⟩
    imod change $$ [$W $Y] with W
    imodintro
    iframe)
  cases u <;> exact step


include proof in
theorem secondCut :
    Fragment γ p (Protect c) (atGuard c n a b u k vs) (atExpiry c n a b u k vs)
      (store c n a b u γ) (point γ x c.generation n) [event] := by
  refine Fragment.lift ((second proof c n a b u).replay (cleanup k u) (resultStack n vs u))
    ?_ (consume_guard c n a b γ u (n+1))
  refine ⟨⟨[localScope,params],rfl⟩,⟨[localScope,params],rfl⟩,?_⟩
  intro j hold
  rcases hold with rfl|rfl <;> cases u <;> rfl

theorem resumeCaller :
    Fragment γ p (Protect c) (atExpiry c n a b u k vs) (destination c n u k vs)
      iprop(point γ x c.generation n ∗ paramOwn γ a b) (point γ x c.generation n) [] := by
  refine Fragment.lift ?_ ?_ ?_
  · have last : Drain p [] (destroyed c n a b (n+1) u).leave
        (destroyed c n a b (n+1) u).leave [] := .nil
    cases u
    · refine To.step (u := .live (.jump .ret :: .endCall fn .int :: k)
        (.num (n+1) :: vs) (destroyed c n a b (n+1) false).leave) rfl rfl ?_
      change To p _ (.live k (.num (n+1) :: vs) (normal c n))
      have eq : (destroyed c n a b (n+1) false).leave.leave = normal c n := by rfl'
      rw [← eq]
      exact last.jump rfl rfl
    · refine To.step (u := .live (.propagate ex :: .endCall fn .int :: k)
        vs (destroyed c n a b (n+1) true).leave) rfl rfl ?_
      change To p _ (.live (.propagate ex :: k) vs (thrown c n))
      have eq : (destroyed c n a b (n+1) true).leave.leave = thrown c n := by rfl'
      rw [← eq]
      exact last.propagate rfl rfl
  · refine ⟨⟨[localScope,params],rfl⟩,⟨[],by cases u <;> rfl⟩,?_⟩
    intro j hold
    rcases hold with rfl | rfl <;> cases u <;> rfl
  · change world γ (destroyed c n a b (n+1) u) ∗ point γ x c.generation n ∗ paramOwn γ a b ⊢
      |==> (world γ (callerOut c n u) ∗ point γ x c.generation n)
    unfold paramOwn
    iintro ⟨W,X,A,B⟩
    imod drop_parameters c n a b γ u $$ [$W $A $B] with W
    imodintro
    iframe

include proof in
/-- Two independently verified releases and the actual parameter-scope
    expiry. The frame may include rights to either of the caller's live
    blocks. Both branches return that exact same frame. -/
theorem replay (F : Assertion) :
    Fragment γ p (Protect c) (start c n a b u id k vs) (destination c n u k vs)
      iprop((prepared c n a b u γ ∗ paramOwn γ a b) ∗ F)
      iprop(point γ x c.generation n ∗ F) [event] :=
  ((((firstCut proof c n a b u id k vs γ).bind (secondCut proof c n a b u k vs γ)).frame
    (paramOwn γ a b)).bind (resumeCaller c n a b u k vs γ)).frame F


theorem header (main : Stmt) : Release (Applications.Restoration.Header.unit main) :=
  Applications.Restoration.Header.guardDispose main

/-- The proof can also consume the original hand-written fixture's
    member proof. Its endpoint is the historical finish contract. -/
theorem fixture :
    Segment restore (Logic.resume (.leave :: .endCall fn .int :: k) vs (leaving n u)
        (localBefore c n a b u id))
      (if u then .live (.propagate ex :: k) vs (thrown c n)
       else .live k (.num (n+1) :: vs) (normal c n)) [event] := by
  have run := (replay Applications.Restoration.guardDispose c n a b u id k vs 0 iprop(True)).path
  cases u <;> exact run

include proof in
/-- Reuse the complete schedule inside the source proof. The same
    private y permission is consumed before the guard, with the outer
    parameter tickets framed through both operations. -/
theorem clean {ctx : Activation.Context p} {pend : Activation.Pending} {jobs : Jobs}
    {hs : List Activation.Held} {m : Memory} {P : Assertion} {Q : Ensures}
    (queue : jobs = (schedule proof c n a b u id).jobs)
    (input : m = localBefore c n a b u id)
    (ready : P ⊢ point γ x c.generation (n+1) ∗
      Applications.Restoration.guardOwn γ (owed c n a b (n+1) u) n)
    (next : Activation.Cleaning γ ctx pend [] (destroyed c n a b (n+1) u)
      (point γ x c.generation n) hs (Activation.prepended [event] Q)) :
    Activation.Cleaning γ ctx pend jobs m P (⟨younger,0,n+1⟩ :: hs) Q := by
  subst jobs m
  have frame : Preserves (localBefore c n a b u id) (owed c n a b (n+1) u) younger := by
    cases u <;> cpp_preserve
  have change := end_point (γ := γ) (g := 0) (n := n+1) (by cases u <;> rfl) frame
  refine Activation.thenAct (exit := .fall) (rest := .expire :: pend.code ctx.ret)
    (stack := pend.values ctx.stack) (out := destroyed c n a b (n+1) u)
    (R := Activation.covered γ (point γ x c.generation n) hs) (u := [event]) ?_ next
  refine Action.lift
    ((schedule proof c n a b u id).replay (.expire :: pend.code ctx.ret)
      (pend.values ctx.stack)) ?_
  simp only [Activation.covered,Activation.privateInts]
  iintro ⟨W,H,Y,T⟩
  ihave ⟨X,G⟩ := ready $$ H
  imod change $$ [$W $Y] with W
  ihave G := (show Applications.Restoration.guardOwn γ (owed c n a b (n+1) u) n ⊢
    guardOwn γ (owed c n a b (n+1) u) n from .rfl) $$ G
  imod consume_guard c n a b γ u (n+1) $$ [$W $X $G] with ⟨W,X⟩
  imodintro
  iframe

end BoundaryReplay.Recovery
