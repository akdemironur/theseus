import Theseus.Framework.Lower

/-! A candidate lowering to be checked against the selected native body.
Pending reference commands are related pointwise to target instructions. -/
namespace Theseus.Framework.Lower

def intL (s : String) : Info := ⟨.int,.lvalue,s⟩
def intR (s : String) : Info := ⟨.int,.prvalue,s⟩
def boolR (s : String) : Info := ⟨.bool,.prvalue,s⟩
def recordL (s : String) : Info := ⟨.record "SearchKey",.lvalue,s⟩

def Place.emit : Place → Expr
  | .localInt r => .var (intL r.site) r.decl.id
  | .field site base member =>
    .member (intL site) (.var (recordL base.site) base.decl.id) member.id

def RValue.emit : RValue → Expr
  | .literal site n => .lit (intR site) n
  | .load site arg => .cast (intR site) "LValueToRValue" arg.emit

theorem RValue.info (v : RValue) : v.emit.info = intR v.site := by cases v <;> rfl

theorem RValue.direct (v : RValue) (i : Info) (x : Expr) : v.emit ≠ .cleanup i x := by
  cases v <;> simp [emit]

def Test.emit (t : Test) : Expr := .binary (boolR t.site) t.op.text t.lhs.emit t.rhs.emit

def Init.emit (d : Init) : Stmt := .seq [.decl d.param d.val.emit]

def Plus.emit (t : Plus) : Expr :=
  .binary (intL t.site) "+=" (.var (intL t.lhs.site) t.lhs.decl.id) t.rhs.emit

def Tick.emit (t : Tick) : Expr :=
  .unary (intL t.site) "++" false (.var (intL t.lhs.site) t.lhs.decl.id)

def Action.emit : Action → Stmt
  | .cont => .cont
  | .ret v => .ret (some v.emit)

def Test.guard (t : Test) (a : Action) : Stmt :=
  .branch t.emit (.block [a.emit]) .skip

def Cycle.iter (l : Cycle) : Stmt :=
  .block ([l.temp.emit,l.bypass.guard .cont] ++
    l.update.toList.map (fun t => .eval t.emit) ++ [l.stop.guard (.ret l.result)])

def Cycle.check (l : Cycle) : Stmt :=
  .loop l.test.emit l.iter (.eval l.tick.emit) true

def Cycle.emit (l : Cycle) : Stmt := .block [l.init.emit,l.check]

def Fn.body (f : Fn) : Stmt :=
  .block (f.outer.toList.map Init.emit ++ [f.loop.emit,.ret (some f.fallback.emit)])

def Fn.param (f : Fn) : Param :=
  ⟨f.arg.id,if f.keyRef then .record "SearchKey" else .int, f.keyRef⟩

def Fn.emit (f : Fn) : Func := ⟨f.key,[f.param],.int,f.body,false⟩

def Exit.jump : Exit → Jump
  | .ret => .ret
  | .cont => .cont

def Cycle.latch (l : Cycle) : Instr := .again l.test.emit l.iter (.eval l.tick.emit)

def Order.rev : Order → Bool
  | .left => false
  | .right => true

def Cmd.code : Cmd → Instr
  | .enter f => .exec f.body
  | .startFor l => .exec l.emit
  | .first l => .exec l.check
  | .iteration l => .exec l.iter
  | .localDecl d => .exec d.emit
  | .reserve d => .exec (.decl d.param d.val.emit)
  | .init d a => .initLocal (intR d.val.site) d.param a
  | .guard t a => .exec (t.guard a)
  | .branch s a => .choose (boolR s) [.exec (.block [a.emit])] [.exec .skip]
  | .actBlock act => .exec (.block [act.emit])
  | .perform act => .exec act.emit
  | .skip => .exec .skip
  | .decideLoop l => .choose (boolR l.test.site) [.exec l.iter, l.latch] []
  | .again l => l.latch
  | .evalTick t => .exec (.eval t.emit)
  | .tick t => .eval t.emit
  | .inc site => .unary (intL site) "++" false
  | .evalPlus a => .exec (.eval a.emit)
  | .plus a => .eval a.emit
  | .add site => .binary (intL site) "+=" true
  | .compare t => .eval t.emit
  | .cmp site op ord => .binary (boolR site) op.text ord.rev
  | .val v => .eval v.emit
  | .place p => .eval p.emit
  | .base r => .eval (.var (recordL r.site) r.decl.id)
  | .field site id => .field (intL site) id
  | .load site => .cast (intR site) "LValueToRValue"
  | .discard => .drop
  | .leave => .leave
  | .expire => .expire
  | .resume j => .jump j.jump
  | .frame key => .endCall key .int

def Config.image : Config → State
  | .live pc vs m => .live (pc.map Cmd.code) vs m
  | .final out => .final out

theorem exit_correct (j : Exit) (k : Pending) :
    (exitPath j k).map Cmd.code = unwind j.jump (k.map Cmd.code) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    case again => cases j <;> first | rfl | exact ih
    all_goals first | rfl | exact ih

theorem silent (pc : Pending) (vs : Stack) (m : Memory) (out : State) :
    Ledger.observe (Config.live pc vs m).image out = [] := by
  cases pc with
  | nil => rfl
  | cons c k =>
    cases c
    case val v => cases v <;> rfl
    case place p => cases p <;> rfl
    all_goals rfl

end Theseus.Framework.Lower
