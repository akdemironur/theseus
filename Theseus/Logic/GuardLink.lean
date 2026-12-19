import Theseus.Logic.GuardSpec
import Theseus.Logic.GuardIris

/-! The Iris proof at the middle call uses only BumpSpec. The assertion
retained by attempt contains the saved field, both formal arguments
and the continuation supplied by its own caller. -/
noncomputable section
namespace Theseus.Logic.Guard
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def afterBump (k : Code) : Code :=
  .initLocal callInfo y (addr 9) :: .exec statements[2]! :: suffix k

def afterGuard (k : Code) : Code := .exec statements[1]! :: .exec statements[2]! :: suffix k

theorem reserve_call (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    To restore (.live (afterGuard k) vs (constructed c n a b))
      (.live (.invoke callInfo "_Z4bumpRi" [0] :: afterBump k) (.loc x :: vs)
        (localMem c n a b n reserved)) := by
  guard_block

theorem before_bump (ctorSpec : Constructor) (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    To restore (.live (statements.map Instr.exec ++ continuation k) vs (entering c n a b).enter)
      (.live (.invoke callInfo "_Z4bumpRi" [0] :: afterBump k) (.loc x :: vs)
        (localMem c n a b n reserved)) :=
  (ctorSpec c n a b (afterGuard k) vs).1.trans (reserve_call c n a b k vs)

theorem cleanup_path (c : Caller) (n a b : Int) (k : Code) (vs : Stack)
    (safe : escapesCleanup ex k = false) :
    To restore
      (.live (afterBump k) (.num (n+1) :: vs) (localMem c n a b (n+1) reserved))
      (launch c n a b k vs (decide (a < b))) := by
  have init : To restore
      (.live (afterBump k) (.num (n+1) :: vs) (localMem c n a b (n+1) reserved))
      (.live (.exec statements[2]! :: suffix k) vs (ready c n a b)) := by guard_block
  refine (init.trans (compare_params c n a b (suffix k) vs)).trans (w := []) ?_
  by_cases lt : a < b
  · rw [decide_eq_true lt]
    exact throw_cleanup c n a b k vs safe
  · rw [decide_eq_false lt]
    exact return_cleanup c n a b k vs

theorem after_bump (dtorSpec : Destructor) (c : Caller) (n a b : Int) (k : Code) (vs : Stack)
    (safe : escapesCleanup ex k = false) :
    Segment restore
      (.live (afterBump k) (.num (n+1) :: vs) (localMem c n a b (n+1) reserved))
      (resume c n a b k vs) [event] := by
  have path := (cleanup_path c n a b k vs safe).trans
    (discharge dtorSpec c n a b k vs (decide (a < b)))
  simpa only [resumeAt, decide_eq_true_eq, resume, List.nil_append] using path

def retained (γ : GName) (c : Caller) (n a b : Int) : Assertion := iprop(
  guardOwn γ (localMem c n a b n reserved) n ∗ point γ (addr 4) 0 a ∗ point γ (addr 5) 0 b)

theorem before_resources (γ : GName) (c : Caller) (n a b : Int) :
    world γ (c.mem n) ⊢ |==> (world γ (localMem c n a b n reserved) ∗ retained γ c n a b) := by
  unfold retained
  iintro W
  imod own_parameters c n a b γ $$ W with ⟨W,A,B⟩
  imod own_guard c n a b γ (ctor_owns ..) $$ W with ⟨W,G⟩
  ihave ⟨W,G⟩ := reserve_borrow c n a b γ $$ [$W $G]
  imodintro
  iframe

theorem after_resources (γ : GName) (c : Caller) (n a b : Int) :
    world γ (localMem c n a b (n+1) reserved) ∗ point γ x c.generation (n+1) ∗
      retained γ c n a b ⊢ |==>
      (world γ (if a < b then thrown c n else normal c n) ∗ point γ x c.generation n) := by
  have drop := drop_parameters c n a b γ (decide (a < b))
  simp only [callerOut, decide_eq_true_eq] at drop
  unfold retained
  iintro ⟨W,X,G,A,B⟩
  ihave G := guard_after_bump c n a b γ $$ G
  ihave ⟨W,G⟩ := begin_cleanup c n a b γ (decide (a < b)) $$ [$W $G]
  imod consume_guard c n a b γ (decide (a < b)) (n+1) $$ [$W $X $G] with ⟨W,X⟩
  imod drop $$ [$W $A $B] with W
  imodintro
  iframe

theorem finish_attempt (γ : GName) (c : Caller) (n a b : Int) (k : Code) (vs : Stack)
    (w : Word) (Φ : Post) :
    world γ (localMem c n a b (n+1) reserved) ∗ point γ x c.generation (n+1) ∗
      retained γ c n a b ∗ cont γ restore k vs (attemptPost γ c n a b) w Φ ⊢
      wp restore (resume c n a b k vs) (w ++ [event]) Φ := by
  refine BIBase.Entails.trans ?_ wp_update
  unfold cont
  iintro ⟨W,X,F,K⟩
  imod after_resources γ c n a b $$ [$W $X $F] with ⟨W,X⟩
  imodintro
  by_cases lt : a < b
  · simp only [resume,ite_eq_left lt]
    ispecialize K $$ %(.raised ex) %(thrown c n) %([event]) W
    simp only [Logic.resume]
    iapply K
    simp only [attemptPost,ite_eq_left lt]
    iframe
    ipureintro
    exact ⟨trivial,trivial,trivial,rfl⟩
  · simp only [resume,ite_eq_right lt]
    ispecialize K $$ %(.value (.num (n+1))) %(normal c n) %([event]) W
    simp only [Logic.resume]
    iapply K
    simp only [attemptPost,ite_eq_right lt]
    iframe
    ipureintro
    exact ⟨trivial,trivial,trivial⟩

theorem attempt_spec (ctorSpec : Constructor) (dtorSpec : Destructor)
    (bump : BumpSpec restore) : AttemptSpec := by
  intro γ i order args k vs c n a b gatherOK safe fits room _ _
  intro w Φ
  refine To.wp ((invoke_attempt i order args k vs c n a b gatherOK).trans
    (before_bump ctorSpec c n a b k vs)) ?_
  let K := cont γ restore k vs (attemptPost γ c n a b) w Φ
  have call := call_frame (bump γ callInfo (afterBump k) vs
    (localMem c n a b n reserved) x c.generation n fits room) iprop(retained γ c n a b ∗ K)
  have supply : world γ (c.mem n) ∗ point γ x c.generation n ∗ K ⊢
      |==> (world γ (localMem c n a b n reserved) ∗ point γ x c.generation n ∗
        retained γ c n a b ∗ K) := by
    iintro ⟨W,X,H⟩
    imod before_resources γ c n a b $$ W with ⟨W,F⟩
    imodintro
    iframe
  refine supply.trans ((bupd_mono (Triple.use call ?_)).trans wp_update)
  intro e out v
  simp only [intPost]
  iintro ⟨W,⟨%post,X⟩,F,H⟩
  obtain ⟨rfl,⟨block,ok,rfl⟩,rfl⟩ := post
  have hx : HasInt (localMem c n a b n reserved) x (c.cell n) n :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases ok.unique hx
  have tail := Segment.wp (after_bump dtorSpec c n a b k vs safe)
    (finish_attempt γ c n a b k vs w Φ)
  have update : putInt (localMem c n a b n reserved) x (c.cell n) (n+1) =
      localMem c n a b (n+1) reserved := rfl
  rw [update]
  simp only [List.append_nil, Logic.resume]
  iapply tail
  iframe

end Theseus.Logic.Guard
