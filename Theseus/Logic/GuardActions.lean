import Theseus.Logic.Action
import Theseus.Logic.GuardLink

/-! An Iris proof with three abstract callees. Registration issues the
guard's saved permission. While bump runs, the guard, the two parameter
cells and the caller's continuation are all frames. The destructor
consumes that same permission before the return or exceptional exit. -/
noncomputable section
namespace Theseus.Logic.Guard
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def ConstructorSpec : Prop :=
  ∀ (γ : GName) (c : Caller) (n a b : Int) (k : Code) (vs : Stack),
    Action γ restore
      (.live (.exec statements[0]! :: k) vs (entering c n a b).enter)
      (entering c n a b).enter (point γ x c.generation n)
      k vs .fall (constructed c n a b) []
      iprop(point γ x c.generation n ∗ guardOwn γ (constructed c n a b) n)

def DestructorSpec : Prop :=
  ∀ (γ : GName) (c : Caller) (n a b v : Int) (u : Bool) (k : Code) (vs : Stack),
    Action γ restore
      (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v u))
      (owed c n a b v u)
      iprop(point γ x c.generation v ∗ guardOwn γ (owed c n a b v u) n)
      k vs .fall (destroyed c n a b v u) [event] (point γ x c.generation n)

theorem constructor_spec (body : Constructor) : ConstructorSpec := by
  intro γ c n a b k vs
  obtain ⟨path,token⟩ := body c n a b k vs
  refine Action.lift path ?_
  iintro ⟨W,X⟩
  imod own_guard c n a b γ token $$ W with ⟨W,G⟩
  imodintro
  iframe

theorem destructor_spec (body : Destructor) : DestructorSpec := by
  intro γ c n a b v u k vs
  refine Triple.inspect (φ := Obligation (owed c n a b v u) n) ?_ ?_
  · unfold guardOwn GuardRep
    iintro ⟨-,-,%token,-⟩
    ipureintro
    exact token
  intro token
  exact Action.lift (body c n a b v u k vs token).1 (consume_guard c n a b γ u v)

def paramOwn (γ : GName) (a b : Int) := iprop(point γ (addr 4) 0 a ∗ point γ (addr 5) 0 b)
def resultExit (n : Int) (u : Bool) : Exit := if u then .raised ex else .value (.num (n+1))

variable (γ : GName) (c : Caller) (n a b : Int) (k : Code) (vs : Stack)

theorem enter_action (i : Info) (order : List Nat) (args : Stack)
    (gatherOK : gather order args = ([.loc x,.num a,.num b],vs)) :
    Action γ restore (.live (.invoke i fn order :: k) args (c.mem n))
      (c.mem n) (point γ x c.generation n)
      (.exec statements[0]! :: afterGuard k) vs .fall (entering c n a b).enter []
      iprop(point γ x c.generation n ∗ paramOwn γ a b) := by
  refine Action.lift (invoke_attempt i order args k vs c n a b gatherOK) ?_
  unfold paramOwn
  iintro ⟨W,X⟩
  imod own_parameters c n a b γ $$ W with ⟨W,A,B⟩
  imodintro
  iframe

theorem reserve_action :
    Action γ restore (.live (afterGuard k) vs (constructed c n a b))
      (constructed c n a b)
      iprop(point γ x c.generation n ∗ guardOwn γ (constructed c n a b) n)
      (.invoke callInfo "_Z4bumpRi" [0] :: afterBump k) (.loc x :: vs) .fall
      (localMem c n a b n reserved) []
      iprop(point γ x c.generation n ∗ guardOwn γ (localMem c n a b n reserved) n) := by
  refine Action.lift (reserve_call c n a b k vs) ?_
  iintro ⟨W,X,G⟩
  ihave ⟨W,G⟩ := reserve_borrow c n a b γ $$ [$W $G]
  imodintro
  iframe

theorem borrow_action (bump : BumpSpec restore) (fits : Fits n) (room : n < 2147483647) :
    Action γ restore
      (.live (.invoke callInfo "_Z4bumpRi" [0] :: afterBump k) (.loc x :: vs)
        (localMem c n a b n reserved))
      (localMem c n a b n reserved) (point γ x c.generation n) (afterBump k) vs
      (.value (.num (n+1))) (localMem c n a b (n+1) reserved) []
      (point γ x c.generation (n+1)) := by
  have call := bump γ callInfo (afterBump k) vs (localMem c n a b n reserved) x c.generation n fits room
  refine Triple.consequence call .rfl ?_
  intro e out word
  unfold intPost
  iintro ⟨%post,X⟩
  obtain ⟨rfl,⟨block,ok,rfl⟩,rfl⟩ := post
  have hx : HasInt (localMem c n a b n reserved) x (c.cell n) n :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases ok.unique hx
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem cleanup_action (safe : escapesCleanup ex k = false) :
    let u := decide (a < b)
    Action γ restore
      (.live (afterBump k) (.num (n+1) :: vs) (localMem c n a b (n+1) reserved))
      (localMem c n a b (n+1) reserved)
      iprop(point γ x c.generation (n+1) ∗ guardOwn γ (localMem c n a b n reserved) n)
      (.destroy dtor (.loc obj) :: cleanup k u) (resultStack n vs u) .fall
      (owed c n a b (n+1) u) []
      iprop(point γ x c.generation (n+1) ∗ guardOwn γ (owed c n a b (n+1) u) n) := by
  intro u
  refine Action.lift (cleanup_path c n a b k vs safe) ?_
  iintro ⟨W,X,G⟩
  ihave G := guard_after_bump c n a b γ $$ G
  ihave ⟨W,G⟩ := begin_cleanup c n a b γ u $$ [$W $G]
  imodintro
  iframe

theorem leave_action (u : Bool) :
    Action γ restore
      (.live (cleanup k u) (resultStack n vs u) (destroyed c n a b (n+1) u))
      (destroyed c n a b (n+1) u)
      iprop(point γ x c.generation n ∗ paramOwn γ a b)
      k vs (resultExit n u) (callerOut c n u) [] (point γ x c.generation n) := by
  apply Action.lift
  · have path := leave_attempt c n a b k vs u
    cases u <;> exact path
  unfold paramOwn
  iintro ⟨W,X,A,B⟩
  imod drop_parameters c n a b γ u $$ [$W $A $B] with W
  imodintro
  iframe

theorem attempt_iris (ctor : ConstructorSpec) (dtor : DestructorSpec)
    (bump : BumpSpec restore) : AttemptSpec := by
  intro γ i order args k vs c n a b gatherOK safe fits room _ _
  let F := paramOwn γ a b
  let G := guardOwn γ (localMem c n a b n reserved) n
  let u := decide (a < b)
  have enter := enter_action γ c n a b k vs i order args gatherOK
  have init := (ctor γ c n a b (afterGuard k) vs).frame F
  have reserve := (reserve_action γ c n a b k vs).frame F
  have call := ((borrow_action γ c n a b k vs bump fits room).frame G).frame F
  have prepare := (cleanup_action γ c n a b k vs safe).frame F
  have cleanup := (dtor γ c n a b (n+1) u (cleanup k u) (resultStack n vs u)).frame F
  have leave := leave_action γ c n a b k vs u
  have verified := (((((enter.bind init).bind reserve).bind call).bind prepare).bind cleanup).bind leave
  apply verified.consequence
  unfold attemptPost
  iintro X
  iframe
  ipureintro
  by_cases h : a < b
  · rw [ite_eq_left h]
    exact ⟨rfl, by simp [resultExit, u, h], by simp [callerOut, u, h], by simp [callerOut, u, h]; rfl⟩
  · rw [ite_eq_right h]
    exact ⟨rfl, by simp [resultExit, u, h], by simp [callerOut, u, h]⟩

end Theseus.Logic.Guard
