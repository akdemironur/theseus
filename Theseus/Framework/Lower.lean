import Theseus.LedgerEvent

/-!
Typed reference semantics for the scalar ordinary-for certificate. The input
has no general expression or statement constructor. Each operand sort has
its own type. A field read requires a named SearchKey lvalue. A comparison
returns bool, a load consumes an int lvalue and returns an int prvalue.
All three declaration sites create signed int objects. Assignment and
prefix increment return lvalues, used only in discarded expressions.

The typed machine shares the core store, arithmetic and fault vocabulary.
It has no access to the program, importer, or target instruction stream.
One source transition includes one administrative action or one computation.
-/
namespace Theseus.Framework.Lower

structure Binder where
  id : String
  owner : String
  path : List Nat
  deriving DecidableEq, Repr

structure Ref where
  site : String
  decl : Binder

inductive Place where
  | localInt (r : Ref)
  | field (site : String) (base : Ref) (member : Binder)

inductive RValue where
  | literal (site : String) (n : Int)
  | load (site : String) (arg : Place)

def RValue.site : RValue → String
  | .literal pos _ | .load pos _ => pos

inductive Op where
  | lt | eq | ge

def Op.text : Op → String
  | .lt => "<"
  | .eq => "=="
  | .ge => ">="

structure Test where
  site : String
  op : Op
  lhs : RValue
  rhs : RValue

structure Init where
  decl : Binder
  val : RValue

def Init.param (i : Init) : Param := ⟨i.decl.id, .int, false⟩

structure Plus where
  site : String
  lhs : Ref
  rhs : RValue

structure Tick where
  site : String
  lhs : Ref

structure Cycle where
  init : Init
  test : Test
  tick : Tick
  temp : Init
  bypass : Test
  update : Option Plus
  stop : Test
  result : RValue

structure Fn where
  key : String
  arg : Binder
  keyRef : Bool
  outer : Option Init
  loop : Cycle
  fallback : RValue

inductive Action where
  | cont | ret (v : RValue)

inductive Exit where
  | ret | cont

inductive Order where
  | left | right
  deriving DecidableEq, Repr

inductive Cmd where
  | enter (f : Fn)
  | startFor (l : Cycle)
  | first (l : Cycle)
  | iteration (l : Cycle)
  | localDecl (d : Init)
  | reserve (d : Init)
  | init (d : Init) (a : Addr)
  | guard (t : Test) (act : Action)
  | branch (site : String) (act : Action)
  | actBlock (act : Action)
  | perform (act : Action)
  | skip
  | decideLoop (l : Cycle)
  | again (l : Cycle)
  | evalTick (i : Tick)
  | tick (i : Tick)
  | inc (site : String)
  | evalPlus (a : Plus)
  | plus (a : Plus)
  | add (site : String)
  | compare (t : Test)
  | cmp (site : String) (op : Op) (ord : Order)
  | val (v : RValue)
  | place (p : Place)
  | base (r : Ref)
  | field (site id : String)
  | load (site : String)
  | discard | leave | expire
  | resume (j : Exit)
  | frame (key : String)

abbrev Pending := List Cmd

inductive Config where
  | live (pc : Pending) (vs : Stack) (store : Memory)
  | final (outcome : Outcome)

/-- Exit a scope before resuming a transfer. Only a continue targets
the latch. A return skips it, including the increment. -/
def exitPath (j : Exit) : Pending → Pending
  | [] => []
  | .leave :: k => .leave :: .resume j :: k
  | .again l :: k =>
    match j with
    | .cont => .again l :: k
    | .ret => exitPath j k
  | .frame _ :: k => .leave :: k
  | _ :: k => exitPath j k

def fault (site : String) : Fault → Config
  | .ub s => .final (.fault (.ub s!"{site}: {s}"))
  | .assertion s => .final (.fault (.assertion s!"{site}: {s}"))
  | .unsupported s => .final (.fault (.unsupported s!"{site}: {s}"))

def empty (site : String) := fault site (.unsupported "empty operand stack")

def push (site : String) (k : Pending) (vs : Stack) (m : Memory) : Checked Value → Config
  | .ok v => .live k (v :: vs) m
  | .error f => fault site f

def storeResult (site : String) (k : Pending) (vs : Stack) : Checked (Memory × Value) → Config
  | .ok (out,v) => .live k (v :: vs) out
  | .error f => fault site f

def choose (site : String) (yes no k : Pending) (vs : Stack) (m : Memory) : Config :=
  match vs with
  | [] => empty site
  | x :: tail =>
    match truth x with
    | .ok true => .live (yes ++ k) tail m
    | .ok false => .live (no ++ k) tail m
    | .error f => fault site f

def combine (site : String) (ty : Ty) (op : String) (ord : Order)
    (k : Pending) (vs : Stack) (m : Memory) : Config :=
  match vs with
  | x :: y :: tail =>
    storeResult site k tail <| match ord with
      | .left => binaryOp m ty op y x
      | .right => binaryOp m ty op x y
  | _ => .final (.fault (.unsupported "missing operands"))

def enterBody (f : Fn) : Pending :=
  f.outer.toList.map Cmd.localDecl ++ [.startFor f.loop, .perform (.ret f.fallback)]

def afterBypass (l : Cycle) : Pending :=
  l.update.toList.map Cmd.evalPlus ++ [.guard l.stop (.ret l.result)]

def iterationBody (l : Cycle) : Pending :=
  .localDecl l.temp :: .guard l.bypass .cont :: afterBypass l

def runCmd (ord : Order) (c : Cmd) (k : Pending) (vs : Stack) (m : Memory) : Config :=
  match c with
  | .enter f => .live (enterBody f ++ .leave :: k) vs m.enter
  | .startFor l => .live (.localDecl l.init :: .first l :: .leave :: k) vs m.enter
  | .first l => .live (.compare l.test :: .decideLoop l :: k) vs m
  | .iteration l => .live (iterationBody l ++ .leave :: k) vs m.enter
  | .localDecl d => .live (.reserve d :: k) vs m
  | .reserve d =>
    match m.reserveLocal d.param with
    | .ok (out,a) => .live (.val d.val :: .init d a :: k) vs out
    | .error f => fault d.val.site f
  | .init d a =>
    match vs with
    | [] => empty d.val.site
    | v :: tail =>
      match m.initScalar a v with
      | .ok out => .live k tail out
      | .error f => fault d.val.site f
  | .guard t act => .live (.compare t :: .branch t.site act :: k) vs m
  | .branch site act => choose site [.actBlock act] [.skip] k vs m
  | .actBlock act => .live (.perform act :: .leave :: k) vs m.enter
  | .perform .cont => .live (exitPath .cont k) vs m
  | .perform (.ret v) => .live (.val v :: .resume .ret :: k) vs m
  | .skip => .live k vs m
  | .decideLoop l => choose l.test.site [.iteration l, .again l] [] k vs m
  | .again l => .live (.evalTick l.tick :: .compare l.test :: .decideLoop l :: k) vs m
  | .evalTick t => .live (.tick t :: .discard :: k) vs m
  | .tick t => .live (.place (.localInt t.lhs) :: .inc t.site :: k) vs m
  | .inc site =>
    match vs with
    | [] => empty site
    | v :: tail => storeResult site k tail (unaryOp m .int "++" false v)
  | .evalPlus t => .live (.plus t :: .discard :: k) vs m
  | .plus t => .live (.val t.rhs :: .place (.localInt t.lhs) :: .add t.site :: k) vs m
  | .add site => combine site .int "+=" .right k vs m
  | .compare t =>
    let rest := Cmd.cmp t.site t.op ord :: k
    match ord with
    | .left => .live (.val t.lhs :: .val t.rhs :: rest) vs m
    | .right => .live (.val t.rhs :: .val t.lhs :: rest) vs m
  | .cmp site op order => combine site .bool op.text order k vs m
  | .val (.literal _ n) => .live k (convert .int n :: vs) m
  | .val (.load site arg) => .live (.place arg :: .load site :: k) vs m
  | .place (.localInt r) => push r.site k vs m (m.lookup r.decl.id)
  | .place (.field site base member) => .live (.base base :: .field site member.id :: k) vs m
  | .base r => push r.site k vs m (m.lookup r.decl.id)
  | .field site id =>
    match vs with
    | [] => empty site
    | v :: tail => push site k tail m (m.member v id)
  | .load site =>
    match vs with
    | [] => empty site
    | v :: tail => push site k tail m (m.load v)
  | .discard => .live k vs.tail m
  | .leave => .live (.expire :: k) vs m
  | .expire => .live k vs m.leave
  | .resume j => .live (exitPath j k) vs m
  | .frame key =>
    if key == "main" then .live (.leave :: k) (.num 0 :: vs) m
    else .final (.fault (.ub s!"control reached end of {key}"))

def next (ord : Order) (pc : Pending) (vs : Stack) (m : Memory) : Config :=
  match pc with
  | [] =>
    match vs with
    | [.num n] => .final (.normal n)
    | _ => .final (.fault (.unsupported "main must return an integer"))
  | c :: k => runCmd ord c k vs m

inductive Move : Config → Config → Prop where
  | take (ord : Order) : Move (.live pc vs m) (next ord pc vs m)

theorem progress (s : Config) :
    (∃ out, s = .final out) ∨ (∀ ord : Order, ∃ pc vs m, s = .live pc vs m ∧
      Move s (next ord pc vs m)) := by
  cases s with
  | final out => exact .inl ⟨out,rfl⟩
  | live pc vs m => exact .inr fun ord => ⟨pc,vs,m,rfl,.take ord⟩

inductive Prefix : Nat → Config → Config → Prop where
  | refl : Prefix 0 s s
  | cons : Move s t → Prefix n t u → Prefix (n+1) s u

def Fn.entry (f : Fn) (m : Memory) : Config := .live [.enter f, .frame f.key] [] m

end Theseus.Framework.Lower
