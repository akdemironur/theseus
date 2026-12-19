import Theseus.Library.Concurrent.Contract
import Theseus.Library.Concurrent.Guard
import Theseus.Library.Queue.ClientArray
import Theseus.Logic.RefSpec

/-! Two invocations of a saturating increment share a single scalar.
The guard and the launch routines belong to the scheduler. The whole
reference call inside the guard runs as ordinary C++ instructions. -/
namespace Theseus.Library.Concurrent.Cell
open Logic Logic.Indexed

def next (x : Int) : Int := if x < 2147483647 then x + 1 else x

def model (n : Int) : Model Unit Int Int where
  start := n
  apply _ _ _ x := ((next x,0),next x)
  eligible _ := True
  cost := 0
  finalCost := 0

def site : Automatic.Site := ⟨"d3",({} : Memory).blocks,{},[{}]⟩
def state (x : Int) := site.install (site.liveInt x)

def read (pos id : String) : Expr :=
  .cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (.var ⟨.int,.lvalue,pos⟩ id)

/-- Open ordinary-call contract for one increment, including saturation. -/
def Spec (p : Program) : Prop :=
  ∀ {x m a b}, HasInt m a b x → Canonical m a x → Fits x →
    ∀ i k vs, To p (.live (.invoke i (refName "bump") [0] :: k) (.loc a :: vs) m)
      (.live k (.num (next x) :: vs) (putInt m a b (next x)))

def callInfo (loc : Guard.Loc) : Info := ⟨.int,.prvalue,loc 13 3⟩

def parameter : Param := ⟨"d1",.int,true⟩

def workerCall (loc : Guard.Loc) : Expr :=
  .call (callInfo loc) (refName "bump") [.var ⟨.int,.lvalue,loc 13 8⟩ parameter.id]

def worker (loc : Guard.Loc) : Func :=
  ⟨"_Z9incrementRi",[parameter],.void,
    .block [Guard.decl "d2" (loc 12 9),.eval (workerCall loc)],false⟩

def sync (loc : Guard.Loc) : List Stmt :=
  [.eval (.call ⟨.void,.prvalue,loc 23 3⟩ "_Z11start_firstRi"
    [.var ⟨.int,.lvalue,loc 23 15⟩ site.id]),
   .eval (.call ⟨.void,.prvalue,loc 24 3⟩ "_Z12start_secondRi"
    [.var ⟨.int,.lvalue,loc 24 16⟩ site.id]),
   .eval (.call ⟨.void,.prvalue,loc 25 3⟩ "_Z10join_firstv" []),
   .eval (.call ⟨.void,.prvalue,loc 26 3⟩ "_Z11join_secondv" [])]

/-- Resolve the borrowed scalar and bind the worker's reference formal.
The expression runs with its two enclosing scopes. Release records the
expression result before the worker discards it. -/
def enter (loc : Guard.Loc) (m : Memory) : State :=
  checked (callInfo loc) do
    let frame ← bindParam m.enter parameter (← m.lookup site.id)
    return .live [.eval (workerCall loc),.leave,.leave] [] frame.enter

def source (loc : Guard.Loc) (n : Int) : Concurrent.Source Unit Int where
  enter _ _ := enter loc
  observe _ _ v _ := match v with | .num x => some (x,0) | _ => none
  pre := [Automatic.Site.localInt site.id (loc 22 15) n]
  sync := sync loc
  post := [.ret (some (read (loc 27 10) site.id))]
  scripts _ := [()]
  initialOut _ := 0

def mainFn (loc : Guard.Loc) (n : Int) : Func :=
  let c := source loc n
  ⟨"main",[],.int,.block (c.pre ++ c.sync ++ c.post),false⟩

/-- Each start passes main's sole scalar by reference to the same worker.
The two guards protect the entire increment, including its return. -/
structure Entry (p : Program) (loc : Guard.Loc) (n : Int) : Prop where
  entry : initial p = (source loc n).main
  declaration : p.funcs.find? (·.name == "main") = some (mainFn loc n)
  guard : Guard.Link p loc
  increment : p.funcs.find? (·.name == "_Z9incrementRi") = some (worker loc)
  first : p.funcs.find? (·.name == "_Z11start_firstRi") = none
  second : p.funcs.find? (·.name == "_Z12start_secondRi") = none
  joinFirst : p.funcs.find? (·.name == "_Z10join_firstv") = none
  joinSecond : p.funcs.find? (·.name == "_Z11join_secondv") = none
  unique : (p.funcs.map Func.name).Nodup
  records : (p.records.map Record.name).Nodup
  runtime : p.constantFns = []
  moduleFree : p.moduleLink = none

end Theseus.Library.Concurrent.Cell
