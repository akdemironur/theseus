import tests.framework.lowering.Check
import Theseus.Framework.LowerControl

namespace Theseus.Tests.Lowering
open Framework Framework.Lower

def numBlock (v : Value) : Block :=
  {storage := .member, ty := some .int, size := 1, fill := v, cells := ∅, position := some (1,0)}

def keyBlock : Block :=
  {storage := .auto, ty := some (.record "SearchKey"), size := 1, fill := .unit, cells := ∅,
   fields := [⟨field.id,false,some ⟨2,0⟩,0⟩], recordBytes := 4}

def findCaller (v : Value) : Memory :=
  ⟨#[none,some keyBlock,some (numBlock v)],[{owned := [1]}]⟩

def findStore (v : Value) : Memory :=
  {findCaller v with scopes := [{names := [(find.arg.id,⟨1,0⟩)]},{owned := [1]}]}

def sumStore (limit : Int) : Memory :=
  ⟨#[none,some {storage := .auto, ty := some .int, size := 1, fill := .uninit,
                 cells := Std.TreeMap.ofList [(0,Value.num limit)]}],
    [{names := [(sum.arg.id,⟨1,0⟩)],owned := [1]},{}]⟩

theorem flatFind (v : Value) : Flat (findStore v) := by simp [Flat,findStore]
theorem flatSum (n : Int) : Flat (sumStore n) := by simp [Flat,sumStore]

theorem callFind (v : Value) :
    enterFunction program find.key [.loc ⟨1,0⟩] [] [] (findCaller v) =
      .ok (Certificate.start findDef.fn (findStore v)) := rfl

theorem callSum (limit : Int) :
    enterFunction program sum.key [.num limit] [] [] {} =
      .ok (Certificate.start sumDef.fn (sumStore limit)) := rfl

/-- Complete prefixes observed at a bypass, its increment, retest, return
and terminal outcome. The first component counts applied increments. -/
def checkpoints (ord : Lower.Order) (s : Config) (byStep retStep : Nat) : Prop :=
  snapshot ord byStep s = some (1,.bypass) ∧
  snapshot ord (byStep+11) s = some (1,.increment) ∧
  snapshot ord (byStep+13) s = some (2,.retest) ∧
  snapshot ord retStep s = some (2,.returning) ∧
  snapshot ord (retStep+20) s = some (2,.normal 2)

theorem sumTrace : checkpoints .left (sum.entry (sumStore 2)) 84 139 := by
  unfold checkpoints
  decide +kernel

theorem findTrace : checkpoints .right (find.entry (findStore (.num 2))) 74 123 := by
  unfold checkpoints
  decide +kernel

theorem sumResult :
    Steps program .all 159 (Certificate.start sumDef.fn (sumStore 2)) (.final (.normal 2)) :=
  (sumSimulation (flatSum 2) (normal_path sumTrace.2.2.2.2)).1

theorem findResult :
    Steps program .all 143 (Certificate.start findDef.fn (findStore (.num 2))) (.final (.normal 2)) :=
  (findSimulation (flatFind _) (normal_path findTrace.2.2.2.2)).1

def missing : Fault := .ub "tests/framework/lowering/loops.hpp:19:26: read of indeterminate value"

theorem typedFault :
    Prefix 37 (find.entry (findStore .uninit)) (.final (.fault missing)) :=
  travel_path (ord := .right) (count := 0) rfl

theorem faultReached :
    Reaches program .all (Certificate.start findDef.fn (findStore .uninit))
      (.final (.fault missing)) :=
  (findSimulation (flatFind _) typedFault).2.reaches

#print axioms sumResult
#print axioms findResult
#print axioms faultReached
end Theseus.Tests.Lowering
