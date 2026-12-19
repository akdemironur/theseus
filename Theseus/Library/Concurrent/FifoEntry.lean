import Theseus.Library.Concurrent.Guard
import Theseus.Library.Concurrent.FifoSource

/-! Translation contract for a pair of straight-line worker bodies. Each
entry must match the imported declarations down to names, types, result
categories, locations, scope boundaries and individual call arguments. -/
namespace Theseus.Library.Concurrent.FIFO

def config (path : String) (n : Nat) (ops : Bool → List Op) : Setup.Config :=
  let row := 41 + (ops false).length + (ops true).length
  ⟨⟨"d18","d19","d20",fun line col => s!"{path}:{line}:{col}",true⟩,
    "d21",row-8,row-7,row-6,row-5,row,n⟩

theorem config_valid {path : String} {n : Nat} {ops : Bool → List Op}
    (pos : 0 < n) (limit : n ≤ 2^30) : Setup.Valid (config path n ops) := by
  refine ⟨rfl,⟨?_,?_,?_⟩,?_,pos,limit⟩ <;> simp [config]

/-- Names are allocated once by the importer in declaration order. -/
structure Formals where
  queue : String
  arg : String

def wrapperFormals (pop : Bool) : Formals :=
  if pop then ⟨"d11","d12"⟩ else ⟨"d8","d9"⟩

def guardId (pop : Bool) := if pop then "d13" else "d10"

def workerFormals (t : Bool) : Formals :=
  if t then ⟨"d16","d17"⟩ else ⟨"d14","d15"⟩

def Formals.params (f : Formals) (byRef : Bool) : List Param :=
  [⟨f.queue,Queue.ty,true⟩,⟨f.arg,.int,byRef⟩]

def wrapperName (pop : Bool) :=
  if pop then "_Z4takeR8IntQueueRi" else "_Z3putR8IntQueuei"

def workerName (t : Bool) :=
  if t then "_Z6secondR8IntQueueRi" else "_Z5firstR8IntQueueRi"

def startName (t : Bool) :=
  if t then "_Z12start_secondR8IntQueueRi" else "_Z11start_firstR8IntQueueRi"

def joinName (t : Bool) := if t then "_Z11join_secondv" else "_Z10join_firstv"

def Op.byRef : Op → Bool
  | .push _ => false
  | .pop => true

def methodName (pop : Bool) := if pop then Queue.popName else Queue.pushName

def receiver (cfg : Setup.Config) (pop : Bool) : Expr :=
  let pos := cfg.d.loc (if pop then 18 else 13) 10
  .unary ⟨.ptr Queue.ty,.prvalue,pos⟩ "&" false
    (.var ⟨Queue.ty,.lvalue,pos⟩ (wrapperFormals pop).queue)

def argument (cfg : Setup.Config) (pop : Bool) : Expr :=
  let pos := if pop then cfg.d.loc 18 20 else cfg.d.loc 13 21
  let v := Expr.var ⟨.int,.lvalue,pos⟩ (wrapperFormals pop).arg
  if pop then v else .cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" v

def guardedCall (cfg : Setup.Config) (pop : Bool) : Expr :=
  .call ⟨.bool,.prvalue,cfg.d.loc (if pop then 18 else 13) 10⟩ (methodName pop)
    [receiver cfg pop,argument cfg pop]

def wrapper (cfg : Setup.Config) (pop : Bool) : Func :=
  let decl := Guard.decl (guardId pop) (cfg.d.loc (if pop then 17 else 12) 9)
  ⟨wrapperName pop,(wrapperFormals pop).params pop,.bool,
    .block [decl,.ret (some (guardedCall cfg pop))],false⟩

def workerArg (cfg : Setup.Config) (t : Bool) (row : Nat) : Op → Expr
  | .push x => Queue.Client.lit (cfg.d.loc row 10) x
  | .pop => .var ⟨.int,.lvalue,cfg.d.loc row 11⟩ (workerFormals t).arg

def workerQueue (cfg : Setup.Config) (t : Bool) (row : Nat) (op : Op) : Expr :=
  .var ⟨Queue.ty,.lvalue,cfg.d.loc row (if op.byRef then 8 else 7)⟩ (workerFormals t).queue

def command (cfg : Setup.Config) (t : Bool) (row : Nat) (op : Op) : Stmt :=
  .eval (.call ⟨.bool,.prvalue,cfg.d.loc row 3⟩ (wrapperName op.byRef)
    [workerQueue cfg t row op,workerArg cfg t row op])

def workerRow (ops : Bool → List Op) (t : Bool) : Nat :=
  if t then 25 + (ops false).length else 22

def statements (cfg : Setup.Config) (t : Bool) : Nat → List Op → List Stmt
  | _, [] => []
  | row, op :: rest => command cfg t row op :: statements cfg t (row+1) rest

def worker (cfg : Setup.Config) (ops : Bool → List Op) (t : Bool) : Func :=
  ⟨workerName t,(workerFormals t).params true,.void,
    .block (statements cfg t (workerRow ops t) (ops t)),false⟩

def mainFn (cfg : Setup.Config) (ops : Bool → List Op) : Func :=
  let c := source cfg ops
  ⟨"main",[],.int,.block (c.pre ++ c.sync ++ c.post),false⟩

structure Entry (p : Program) (cfg : Setup.Config) (ops : Bool → List Op) : Prop where
  main : initial p = (source cfg ops).main
  declaration : p.funcs.find? (·.name == "main") = some (mainFn cfg ops)
  guard : Guard.Link p cfg.d.loc
  wrappers : ∀ pop, p.funcs.find? (·.name == wrapperName pop) = some (wrapper cfg pop)
  workers : ∀ t, p.funcs.find? (·.name == workerName t) = some (worker cfg ops t)
  start : ∀ t, p.funcs.find? (·.name == startName t) = none
  join : ∀ t, p.funcs.find? (·.name == joinName t) = none
  unique : (p.funcs.map Func.name).Nodup
  records : (p.records.map Record.name).Nodup
  runtime : p.constantFns = []
  moduleFree : p.moduleLink = none

end Theseus.Library.Concurrent.FIFO
