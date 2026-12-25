import Imported
import Theseus.Behavior

namespace App
open Theseus

abbrev Input := Int
def inputs : List Input := [-1, 0, 1, 2]
def start (x : Input) : State :=
  .live [.invoke ⟨.int, .prvalue, "test"⟩ symbol [0]] [.num x] {}
def expected (x : Input) : Int := if x > 0 then 1 else 0

def Claim (p : Program) : Prop :=
  ∀ x ∈ inputs, Behavior.MustReach p (start x) (.final (.normal (expected x)))
    (fun s t => RollbackTrace.observe s t = [])

end App
