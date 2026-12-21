import tests.framework.lowering.Witness

namespace Theseus.Tests.Lowering.Controls
open Framework Framework.Lower

/-- Swap only the declaration's owner. The usage position, local ID,
scope, cast and source points all remain unchanged. -/
def swapped (row : Lower.Read) (owner : String) : Lower.Read :=
  {row with decl := {row.decl with owner}}

theorem sumSwapped :
    selectionRead ``program sumDef 0 1 ≠ some (swapped sumRow find.key) ∧
    loweringRead ``program sum 0 ≠ some (swapped sumRow find.key) := by decide +kernel

theorem findSwapped :
    selectionRead ``program findDef 1 0 ≠ some (swapped findRow sum.key) ∧
    loweringRead ``program find 1 ≠ some (swapped findRow sum.key) := by decide +kernel

theorem staleIncluded :
    ¬ Certificate program ``program find {field with id := "d8"} findDef findRow [.left,.right] := by
  intro bad
  have h := bad.scopes
  change false = true at h
  contradiction

theorem staleLayout :
    ¬ Algorithm.Checked program (find.schema {field with id := "d8"}) := by
  intro bad
  have h := bad.layout {name := "SearchKey",fields := [⟨"d8",.int,false⟩]} List.mem_cons_self
  have id := congrArg (fun r => r.bind (fun x => x.fields.head?.map Param.id)) h
  change some "d7" = some "d8" at id
  exact (by decide : some "d7" ≠ some "d8") id

theorem omittedOrder :
    ¬ Certificate program ``program sum field sumDef sumRow [.left] := by
  intro bad
  have h := bad.order .right
  simp at h

def mutated (x : Stmt) : Algorithm.Schema :=
  let body := Stmt.block (sum.outer.toList.map Init.emit ++ [x,.ret (some sum.fallback.emit)])
  {sum.schema field with fn := {sum.emit with body}}

def withoutCast : Expr → Expr
  | .cast _ _ e => e
  | e => e

def testOnly (t : Test) :=
  Expr.binary (boolR t.site) t.op.text (withoutCast t.lhs.emit) t.rhs.emit

def missingCast := mutated (.block [sum.loop.init.emit,
  .loop (testOnly sum.loop.test) sum.loop.iter (.eval sum.loop.tick.emit) true])

def flatScope := mutated (.seq [sum.loop.init.emit,sum.loop.check])

def missingIncrement := mutated (.block [sum.loop.init.emit,
  .loop sum.loop.test.emit sum.loop.iter .skip true])

private theorem rejected {shape : Algorithm.Schema} (name : shape.fn.name = sum.key)
    (path : List Nat) (view : Option Occurrence.Node → Bool)
    (yes : view ((Occurrence.Node.stmt sumDef.fn.body).atPath path) = true)
    (no : view ((Occurrence.Node.stmt shape.fn.body).atPath path) = false) :
    ¬ Algorithm.Checked program shape := by
  intro bad
  rw [bad.selected sumDef (sumOK.owner.trans name.symm),no] at yes
  contradiction

theorem castRejected : ¬ Algorithm.Checked program missingCast :=
  rejected rfl [1,1,0,0] (fun
    | some (.expr (.cast _ "LValueToRValue" _)) => true
    | _ => false) rfl rfl

theorem flatRejected : ¬ Algorithm.Checked program flatScope :=
  rejected rfl [1] (fun
    | some (.stmt (.block _)) => true
    | _ => false) rfl rfl

theorem incrementRejected : ¬ Algorithm.Checked program missingIncrement :=
  rejected rfl [1,1,2] (fun
    | some (.stmt (.eval (.unary _ "++" false _))) => true
    | _ => false) rfl rfl

/-- The return value is already stored on the stack. The loop latch
must be discarded on the next transfer, even though it is pending. -/
theorem noIncrementAfterReturn (l : Cycle) (m : Memory) (v : Value) (k : Code) :
    ¬ Step program .all
      (.live (.jump .ret :: l.latch :: .leave :: k) [v] m)
      (.live (l.latch :: .leave :: k) [v] m) := by
  intro bad
  cases bad

theorem hiddenFault :
    ¬ (∀ f, ¬ Reaches program .all (Certificate.start findDef.fn (findStore .uninit))
      (.final (.fault f))) :=
  fun bad => bad _ faultReached

/-- Replacing a possibly faulting field load by the successful value
from the other witness is a different body with exactly the same ABI. -/
def hiddenRead : Fn :=
  let stop := {find.loop.stop with rhs := .literal find.loop.stop.rhs.site 2}
  {find with loop := {find.loop with stop}}

theorem hiddenReadRejected : ¬ Algorithm.Checked program (hiddenRead.schema field) := by
  intro bad
  have eq := bad.selected findDef rfl
  let isLoad := fun fn : Func =>
    match (Occurrence.Node.stmt fn.body).atPath [0,1,1,2,0,1] with
    | some (.expr (.cast _ "LValueToRValue" (.member ..))) => true
    | _ => false
  have h := congrArg isLoad eq
  change true = false at h
  contradiction

/-- At the actual continue checkpoint the induction variable is one.
An increment appended to the body is discarded along with the rest of
that body. A skip in the latch cannot recover the missed update. -/
def atContinue : Memory :=
  match travel .right 74 (find.entry (findStore (.num 2))) with
  | some (_, .live _ _ m) => m
  | _ => {}

def tailCode : Pending :=
  [.leave,.perform (.ret find.fallback),.leave,.frame find.key]

theorem throughContinue :
    Prefix 74 (find.entry (findStore (.num 2)))
      (continuePoint find.loop tailCode [] atContinue) :=
  travel_path (ord := .right) (count := 1) rfl

def naiveBody (l : Cycle) : Stmt :=
  match l.iter with
  | .block items => .block (items ++ [.eval l.tick.emit])
  | other => other

def naiveLatch (l : Cycle) : Instr := .again l.test.emit (naiveBody l) .skip

theorem appendSkipped (l : Cycle) (k : Code) :
    unwind .cont (.exec (.eval l.tick.emit) :: .leave :: naiveLatch l :: k) =
      .leave :: .jump .cont :: naiveLatch l :: k := rfl

def afterScopes := atContinue.leave.leave

def iVal (m : Memory) : Checked Value := do m.load (← m.lookup find.loop.init.decl.id)

/-- The naive latch retests with one. The actual latch reaches its
retest with two. Both facts concern the same execution before continue. -/
theorem naiveRetest (k : Code) :
    Steps program .all 2 (.live (naiveLatch find.loop :: k) [] afterScopes)
      (.live (loopTest find.loop.test.emit (naiveBody find.loop) .skip ++ k) [] afterScopes) ∧
    iVal afterScopes = .ok (.num 1) :=
  ⟨.cons .again (.cons .skip .refl),rfl⟩

def actualAfter : Memory :=
  match travel .right 13 (continuePoint find.loop tailCode [] atContinue) with
  | some (_, .live _ _ m) => m
  | _ => {}

theorem actualRetest :
    travel .right 13 (continuePoint find.loop tailCode [] atContinue) =
      some (1,retest find.loop tailCode [] actualAfter) ∧
    iVal actualAfter = .ok (.num 2) :=
  ⟨rfl,rfl⟩

theorem actualSteps :
    Steps program .all 13 (continuePoint find.loop tailCode [] atContinue).image
      (retest find.loop tailCode [] actualAfter).image := by
  have ready := (throughContinue.simulate program (flatFind _)).2.2
  exact ((travel_path actualRetest.1).simulate program ready).1

def naivePoint (k : Code) : State :=
  .live (.exec .cont :: .leave ::
    .exec (find.loop.stop.guard (.ret find.loop.result)) ::
    .exec (.eval find.loop.tick.emit) :: .leave :: naiveLatch find.loop :: k) [] atContinue

private theorem leaveFlat {m : Memory} (ready : Flat m) (k : Code) :
    Step program .all (.live (.leave :: k) [] m) (.live (.expire :: k) [] m) := by
  have step := Step.leave (p := program) (mode := .all) (m := m) (k := k) (vs := [])
  rw [ready.cleanup] at step
  exact step

theorem naiveSteps (k : Code) :
    Steps program .all 9 (naivePoint k)
      (.live (loopTest find.loop.test.emit (naiveBody find.loop) .skip ++ k) [] afterScopes) := by
  have clean : Flat atContinue := (throughContinue.simulate program (flatFind _)).2.2
  refine .cons .cont (.cons (leaveFlat clean _) (.cons .expire (.cons .jump ?_)))
  exact .cons (leaveFlat clean.leave _) (.cons .expire (.cons .jump (naiveRetest k).1))

end Theseus.Tests.Lowering.Controls
