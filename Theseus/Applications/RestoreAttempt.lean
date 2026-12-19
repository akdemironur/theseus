import Theseus.Applications.RestoreContracts
import Theseus.Framework.Route

/-! Open proof with separate constructor, effect and destructor contracts.
The two branch paths rejoin at the next destructor, with the result or
the live exception still suspended by the machine. -/
noncomputable section
namespace Theseus.Applications.Restoration
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

def call := cpp_select% (callLocal statements[1]!)
def argsAt (i : Nat) := addr (params.owned.reverse[i]!)
def resultSlot := addr localScope.owned.head!

def rest (i : Nat) (k : Code) :=
  (statements.drop i).map Instr.exec ++ .leave :: .endCall fn .int :: k

def installed (c : Caller) (n a b : Int) (u : Bool) :=
  let m := localMem c n a b (n+1) (integer (n+1) call.id)
  if u then {m with blocks := m.blocks.push (some (exceptionBlock (n+1)))} else m

def after (k : Code) (u : Bool) : Code :=
  .expire :: (if u then .propagate ex else .jump .ret) :: .endCall fn .int :: k

def values (n : Int) (vs : Stack) (u : Bool) := if u then vs else .num (n+1) :: vs

def resumeCleanup (c : Caller) (n a b : Int) (k : Code) (vs : Stack) (u : Bool) : State :=
  .live (.destroy dtor (.loc obj) :: after k u) (values n vs u) (owed c n a b (n+1) u)

variable (c : Caller) (n a b : Int) (k : Code) (vs : Stack)

theorem retire (u : Bool) :
    Drain restore [("",.loc resultSlot)] (installed c n a b u) (owed c n a b (n+1) u) [] := by
  have action := Dispose.leaf (p := restore) (a := resultSlot) (m := installed c n a b u)
    (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)
  cases u <;> exact .cons action .nil

theorem route (safe : escapesCleanup ex k = false) :
    To restore (.live (.initLocal call.info call.target resultSlot :: rest 2 k)
        (.num (n+1) :: vs) (localMem c n a b (n+1) reserved))
      (resumeCleanup c n a b k vs (decide (a < b))) := by
  let m := installed c n a b false
  let raised := installed c n a b true
  have y : HasInt m resultSlot (integer (n+1) call.id) (n+1) :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine (Arguments.initInt (out := m) rfl).trans ?_
  apply Framework.branch (P := a < b)
  · apply Source.Test.lt ⟨rfl,rfl,rfl⟩
    · exact Source.Reads.localInt (a := argsAt 0) rfl rfl
    · exact Source.Reads.localInt (a := argsAt 1) rfl rfl
  · intro yes
    rw [decide_eq_true yes]
    have live : HasInt m.enter resultSlot (integer (n+1) call.id) (n+1) :=
      y.transport rfl rfl
    refine Segment.trans (v := []) (w := [])
      (t := .live (.propagate ex :: rest 3 k) vs raised) ?_ ?_
    · apply throwBlock (out := raised.enter) (v := ex.loc) (n := n+1)
      · exact Eval.load (Eval.cast (v := .loc resultSlot) (Eval.var rfl) (by decide) rfl) live
      · rfl
      · rfl
      · rfl
      · exact safe
      · rfl
    exact (retire c n a b true).untilRaise (ys := [(dtor,.loc obj)])
      (rest := .endCall fn .int :: k) rfl rfl
  · intro no
    rw [decide_eq_false no]
    refine (Exec.skip _ _).trans ((Arguments.ret (Eval.load (Eval.var rfl) y)).trans ?_)
    exact (retire c n a b false).untilJump (ys := [(dtor,.loc obj)])
      (rest := .jump .ret :: .endCall fn .int :: k) rfl rfl

def outcome (n : Int) (u : Bool) : Exit :=
  if u then .raised ex else .value (.num (n+1))

def resumed (c : Caller) (n : Int) (u : Bool) :=
  if u then thrown c n else normal c n

theorem finishPath (u : Bool) :
    To restore (.live (after k u) (values n vs u) (destroyed c n a b (n+1) u))
      (Logic.resume k vs (outcome n u) (resumed c n u)) := by
  have last : Drain restore [] (destroyed c n a b (n+1) u).leave
      (destroyed c n a b (n+1) u).leave [] := .nil
  refine To.step (u := .live (after k u).tail (values n vs u)
    (destroyed c n a b (n+1) u).leave) rfl rfl ?_
  have eq : (destroyed c n a b (n+1) u).leave.leave = resumed c n u := by
    cases u <;> rfl'
  rw [← eq]
  cases u
  · exact last.jump rfl rfl
  · exact last.propagate rfl rfl

def parameters (γ : GName) (a b : Int) :=
  iprop(point γ (argsAt 0) 0 a ∗ point γ (argsAt 1) 0 b)

variable (γ : GName)

theorem enterAction (i : Info) (order : List Nat) (stack : Stack)
    (gathered : gather order stack = ([.loc x,.num a,.num b],vs)) :
    Action γ restore (.live (.invoke i fn order :: k) stack (c.mem n)) (c.mem n)
      (point γ x c.generation n) (rest 0 k) vs .fall (entering c n a b).enter []
      iprop(point γ x c.generation n ∗ parameters γ a b) := by
  refine Action.lift (attempt.enterBlock (ss := statements) rfl rfl rfl gathered rfl) ?_
  let mid : Memory := {c.mem n with blocks := (c.mem n).blocks.push (some (integer a))}
  have l : HasInt mid (argsAt 0) (integer a) a :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have r : HasInt (entering c n a b).enter (argsAt 1) (integer b) b :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have first := fresh_point (γ := γ) (m := c.mem n) l rfl (by cpp_preserve)
  have second := fresh_point (γ := γ) (m := mid) r rfl (by cpp_preserve)
  rw [show (integer a).generation = 0 from rfl] at first
  rw [show (integer b).generation = 0 from rfl] at second
  unfold parameters
  iintro ⟨W,X⟩
  imod first $$ W with ⟨W,A⟩
  imod second $$ W with ⟨W,B⟩
  imodintro
  iframe

theorem callAction (bump : BumpSpec restore) (fits : Fits n) (room : n < 2147483647) :
    Action γ restore (.live (rest 1 k) vs (constructed c n a b)) (constructed c n a b)
      (point γ x c.generation n) (.initLocal call.info call.target resultSlot :: rest 2 k)
      vs (.value (.num (n+1))) (localMem c n a b (n+1) reserved) []
      (point γ x c.generation (n+1)) := by
  exact call.effect (slot := resultSlot) (mid := localMem c n a b n reserved)
    (b := c.cell n) (bump.applyAt fits room) rfl (by cpp_preserve) (Eval.var rfl)
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem toCleanup (safe : escapesCleanup ex k = false) :
    let u := decide (a < b)
    Action γ restore (.live (.initLocal call.info call.target resultSlot :: rest 2 k)
      (.num (n+1) :: vs) (localMem c n a b (n+1) reserved)) (localMem c n a b (n+1) reserved)
      iprop(point γ x c.generation (n+1) ∗ guardOwn γ (constructed c n a b) n)
      (.destroy dtor (.loc obj) :: after k u) (values n vs u) .fall (owed c n a b (n+1) u) []
      iprop(point γ x c.generation (n+1) ∗ guardOwn γ (owed c n a b (n+1) u) n) := by
  intro u
  refine Action.lift (route c n a b k vs safe) ?_
  have frame : ∀ t, Preserves (localMem c n a b (n+1) reserved)
      (owed c n a b (n+1) t) Addr.null := by
    rintro (_|_) <;> cpp_preserve
  unfold guardOwn
  iintro ⟨W,X,-,S⟩
  ihave W := keepWorld (frame u) $$ W
  imodintro
  iframe
  ipureintro
  exact (dtor_ready ..).1

theorem finishAction (u : Bool) :
    Action γ restore (.live (after k u) (values n vs u) (destroyed c n a b (n+1) u))
      (destroyed c n a b (n+1) u) iprop(point γ x c.generation n ∗ parameters γ a b)
      k vs (outcome n u) (resumed c n u) [] (point γ x c.generation n) := by
  refine Action.lift (finishPath c n a b k vs u) ?_
  let before := destroyed c n a b (n+1) u
  let mid := {before with blocks := before.blocks.setIfInBounds (argsAt 1).block none}
  have right := end_point (γ := γ) (g := 0) (n := b) (a := argsAt 1) (m := before)
    (m' := mid) (by cases u <;> rfl) (by cases u <;> cpp_preserve)
  have left := end_point (γ := γ) (g := 0) (n := a) (a := argsAt 0) (m := mid)
    (m' := resumed c n u) (by cases u <;> rfl) (by cases u <;> cpp_preserve)
  unfold parameters
  iintro ⟨W,X,A,B⟩
  imod right $$ [$W $B] with W
  imod left $$ [$W $A] with W
  imodintro
  iframe

theorem openAttempt (ctor : ConstructorSpec) (dtor : DestructorSpec) (bump : BumpSpec restore) :
    AttemptSpec := by
  intro γ i order stack k vs c n a b gathered safe fits room _ _
  let u := decide (a < b)
  let P := parameters γ a b
  let G := guardOwn γ (constructed c n a b) n
  have start := enterAction c n a b k vs γ i order stack gathered
  have build := (ctor γ c n a b (rest 1 k) vs).frame P
  have run := ((callAction c n a b k vs γ bump fits room).frame G).frame P
  have prep := (toCleanup c n a b k vs γ safe).frame P
  have close := (dtor γ c n a b (n+1) u (after k u) (values n vs u)).frame P
  have finish := finishAction c n a b k vs γ u
  apply (((((start.bind build).bind run).bind prep).bind close).bind finish).consequence
  unfold attemptPost
  iintro X
  iframe
  ipureintro
  refine ⟨rfl,?_⟩
  by_cases order : a < b
  · simp [u,order,outcome,resumed]
    rfl
  · simp [u,order,outcome,resumed]

end Theseus.Applications.Restoration
