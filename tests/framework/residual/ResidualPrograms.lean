import Theseus.Framework.ResidualMode
import EraseInput
import Theseus.Library.Queue.Library

/-! The two public selectors use the exact generated source positions.
    The erase root is the clear_all loop. Queue indices 1 and 2 are
    IntQueue::try_push and IntQueue::try_pop. -/
namespace ResidualCases
open Theseus Theseus.Framework.Residual InvokeCases Theseus.Library.Queue

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def eraseSites : List Site :=
  [⟨"_Z9clear_allPii",0,[0],.loop⟩,
   ⟨"_Z9clear_allPii",0,[0,1],.block⟩]

def operation (key : String) (pos ret : Nat) : List Site :=
  [⟨key,pos,[0,0],.branch⟩,
   ⟨key,pos,[0,0,1],.block⟩,
   ⟨key,pos,[0,0,2],.skip⟩,
   ⟨key,pos,[0,ret],.returning⟩]

def queueSites : List Site :=
  operation "_ZN8IntQueue8try_pushEi" 1 3 ++ operation "_ZN8IntQueue7try_popERi" 2 4

def eraseRows : List Row := cpp_residual% erase eraseSites

def queueRows : List Row := cpp_residual% library queueSites

theorem eraseBuilt : specialize erase eraseSites = some eraseRows := rfl

theorem queueBuilt : specialize library queueSites = some queueRows := rfl

theorem sizes : eraseRows.length = 2 ∧ queueRows.length = 8 := ⟨rfl,rfl⟩

end ResidualCases
