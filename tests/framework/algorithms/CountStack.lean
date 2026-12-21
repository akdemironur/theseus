import CountExpressions
import CountPaths

/-! Actual invocation and ten declarations in the imported public header.
Each pointer addition exposes both legal operand orders. The numbers below
are local lengths checked against the successor relation. -/
namespace Theseus.Tests.CountStack
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection CountExpressions
open Library Logic Logic.Indexed Logic.Iter CoreLife RollbackTrace

open Silent

def entry : State :=
  .live [.invoke (Dict.info "" .void) caller.fn.name []] [] {}

def finishCode : Code := [.leave,.endCall caller.fn.name .void]

def statement (t : Kind) (r : Mode) := Instr.exec (.eval (expression t r))

def body : Code :=
  [statement .signed .raw, statement .unsigned .raw,
   statement .signed .object, statement .unsigned .object] ++ finishCode

def first := (straight Pair.a 39 entry).getD entry
def second := (arm Pair.a 18 false first).getD entry
def third := (arm Pair.a 24 false second).getD entry
def fourth := (arm Pair.a 26 false third).getD entry

/-- Read the memory out of one arm. The final diamond requires that both
arms reach this exact memory, with the same pending statements. -/
def setup : Memory :=
  match arm Pair.a 9 false fourth with
  | some (.live _ _ m) => m
  | _ => {}

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem arrays : To Pair.a entry first := sound (n := 39) rfl

theorem ptrSigned : To Pair.a first second :=
  diamond (a := 18) (b := 18) rfl rfl
theorem ptrUnsigned : To Pair.a second third :=
  diamond (a := 24) (b := 24) rfl rfl
theorem objSigned : To Pair.a third fourth :=
  diamond (a := 26) (b := 26) rfl rfl
theorem objUnsigned : To Pair.a fourth (.live body [] setup) :=
  diamond (a := 9) (b := 9) rfl rfl

theorem preparedStack : To Pair.a entry (.live body [] setup) :=
  arrays.trans (ptrSigned.trans (ptrUnsigned.trans (objSigned.trans objUnsigned)))

theorem slots : setup.blocks.size = 15 := rfl
#print axioms preparedStack
end Theseus.Tests.CountStack
