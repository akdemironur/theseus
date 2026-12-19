import Theseus.Framework.Parallel
import Theseus.Framework.Client

/-! Parse a two-worker scoped synchronization interface. A decoded plan
by itself is not evidence. Entry checks the complete matched functions,
the external primitive boundary and the scope of every automatic guard. -/
namespace Theseus.Framework.Scoped
open Logic Library.Concurrent

/-- The external implementation starts the indicated workers on the same
reference, joins them in order and uses one mutex. Names are unqualified
source spellings in this fragment. -/
structure ABI where
  guard : String
  lock : String
  unlock : String
  start : Bool → String
  join : Bool → String
  worker : Bool → String
  operation : String

def mangle (name : String) := toString name.utf8ByteSize ++ name
def voidKey (name : String) := "_Z" ++ mangle name ++ "v"
def ABI.ctor (b : ABI) := "_ZN" ++ mangle b.guard ++ "C1Ev"
def ABI.dtor (b : ABI) := "_ZN" ++ mangle b.guard ++ "D1Ev"
def ABI.externals (b : ABI) :=
  [voidKey b.lock,voidKey b.unlock,refName (b.start false),refName (b.start true),
   voidKey (b.join false),voidKey (b.join true)]

structure Section where
  guardId : String
  guardLoc : String
  callLoc : String
  argLoc : String

def Section.invoke (s : Section) (id : String) : Invocation :=
  ⟨id,⟨.int,.prvalue,s.callLoc⟩,⟨.int,.lvalue,s.argLoc⟩⟩

def Section.stmts (s : Section) (b : ABI) (id : String) :=
  [Stmt.seq [.decl ⟨s.guardId,.record b.guard,false⟩
    (.construct ⟨.record b.guard,.prvalue,s.guardLoc⟩ b.ctor [])],
   .eval ((s.invoke id).expr b.operation)]

/-- A single guard spanning the worker body or any finite sequence
of independent braced sections. They carry distinct destructor scopes. -/
inductive Scopes
  | outer (s : Section)
  | inner (ss : List Section)

def Scopes.script (id : String) : Scopes → List Invocation
  | .outer s => [s.invoke id]
  | .inner ss => ss.map (·.invoke id)

def Scopes.body (b : ABI) (id : String) : Scopes → Stmt
  | .outer s => .block (s.stmts b id)
  | .inner ss => .block (ss.map fun s => .block (s.stmts b id))

structure Thread where
  formal : String
  scope : Scopes

def Thread.fn (s : Thread) (b : ABI) (t : Bool) : Func :=
  ⟨refName (b.worker t),[⟨s.formal,.int,true⟩],.void,s.scope.body b s.formal,false⟩

structure Control where
  startLoc : String
  argLoc : String
  joinLoc : String

def Control.start (c : Control) (b : ABI) (t : Bool) (id : String) : Stmt :=
  .eval (.call ⟨.void,.prvalue,c.startLoc⟩ (refName (b.start t))
    [.var ⟨.int,.lvalue,c.argLoc⟩ id])

def Control.join (c : Control) (b : ABI) (t : Bool) : Stmt :=
  .eval (.call ⟨.void,.prvalue,c.joinLoc⟩ (voidKey (b.join t)) [])

structure Plan where
  lockLoc : String
  unlockLoc : String
  id : String
  initLoc : String
  start : Int
  retLoc : String
  control : Bool → Control
  threads : Bool → Thread

def Plan.layout (q : Plan) (b : ABI) : Layout Invocation where
  id := q.id
  name := b.operation
  initLoc := q.initLoc
  retLoc := q.retLoc
  sync := [(q.control false).start b false q.id,(q.control true).start b true q.id,
           (q.control false).join b false,(q.control true).join b true]
  scripts t := (q.threads t).scope.script (q.threads t).formal
  atOp _ s := s

def Plan.mainFn (q : Plan) (b : ABI) : Func :=
  let c := (q.layout b).source q.start
  ⟨"main",[],.int,.block (c.pre ++ c.sync ++ c.post),false⟩

def guardFn (b : ABI) (key name loc : String) (noexcept : Bool) : Func :=
  ⟨key,[⟨"this",.ptr (.record b.guard),false⟩],.void,
    .seq [.block [.eval (.call ⟨.void,.prvalue,loc⟩ (voidKey name) [])]],noexcept⟩

structure Entry (p : Program) (b : ABI) (q : Plan) : Prop where
  initial : Theseus.initial p = ((q.layout b).source q.start).main
  declaration : p.funcs.find? (·.name == "main") = some (q.mainFn b)
  worker : ∀ t, p.funcs.find? (·.name == refName (b.worker t)) = some ((q.threads t).fn b t)
  guard : p.records.find? (·.name == b.guard) =
    some {name := b.guard,fields := [],dtor := some b.dtor}
  acquire : p.funcs.find? (·.name == b.ctor) = some (guardFn b b.ctor b.lock q.lockLoc false)
  release : p.funcs.find? (·.name == b.dtor) = some (guardFn b b.dtor b.unlock q.unlockLoc true)
  primitives : b.externals.all (fun key => (p.funcs.find? (·.name == key)).isNone) = true
  distinct : b.externals.Nodup
  unique : (p.funcs.map Func.name).Nodup
  records : (p.records.map Record.name).Nodup
  runtime : p.constantFns = []
  moduleFree : p.moduleLink = none

structure Checked (p : Program) (b : ABI) where
  plan : Plan
  entry : Entry p b plan

abbrev Parse := Except (List String)

def guardLocation (p : Program) (key name : String) : Parse String := do
  let d ← definition p key
  let .seq [.block [.eval (.call i fn [])]] := d.fn.body
    | throw [key,"requires exactly one primitive call"]
  unless fn == voidKey name do throw [i.atLoc,"expected call to",name,"found",fn]
  return i.atLoc

def sectionAt (b : ABI) (param : String) (ss : List Stmt) : Parse Section := do
  let [.seq [.decl x (.construct guardInfo ctor [])],.eval (.call i fn [.var j arg])] := ss
    | throw ["expected guard declaration followed by one reference call"]
  unless ctor == b.ctor do throw [guardInfo.atLoc,"expected automatic",b.guard]
  unless fn == refName b.operation do throw [i.atLoc,"expected",b.operation,"found",fn]
  unless arg == param do throw [j.atLoc,"expected the worker's borrowed reference"]
  return ⟨x.id,guardInfo.atLoc,i.atLoc,j.atLoc⟩

def threadAt (p : Program) (b : ABI) (t : Bool) : Parse Thread := do
  let d ← definition p (refName (b.worker t))
  let [param] := d.fn.params | throw [d.key,"expected one parameter"]
  let .block ss := d.fn.body | throw [d.key,"expected a worker block"]
  let scope ← match ss with
    | .seq _ :: _ => pure (.outer (← sectionAt b param.id ss) : Scopes)
    | _ => do
      let parts ← ss.mapM fun s => do
        let .block body := s | throw [statementSite s,"expected a scoped guard block"]
        sectionAt b param.id body
      pure (.inner parts)
  return ⟨param.id,scope⟩

def controlAt (b : ABI) (id : String) (t : Bool) (start join : Stmt) : Parse Control := do
  let .eval (.call i fn [.var j arg]) := start
    | throw [statementSite start,"expected a worker launch"]
  let .eval (.call k endFn []) := join
    | throw [statementSite join,"expected a worker join"]
  unless fn == refName (b.start t) && arg == id do throw [i.atLoc,"expected",b.start t]
  unless endFn == voidKey (b.join t) do throw [k.atLoc,"expected",b.join t]
  return ⟨i.atLoc,j.atLoc,k.atLoc⟩

def parse (p : Program) (b : ABI) : Parse Plan := do
  let main ← definition p "main"
  let .block [.seq [.decl x (.lit i n)],a,c,u,v,
      .ret (some (.cast k "LValueToRValue" (.var _ arg)))] := main.fn.body
    | throw ["expected an initialized scalar, two starts, two joins and a final read"]
  unless arg == x.id do throw [k.atLoc,"expected the shared integer after join"]
  let l ← controlAt b x.id false a u
  let r ← controlAt b x.id true c v
  let first ← threadAt p b false
  let second ← threadAt p b true
  return ⟨← guardLocation p b.ctor b.lock,← guardLocation p b.dtor b.unlock,x.id,
    i.atLoc,n,k.atLoc,(fun t => if t then r else l),fun t => if t then second else first⟩

macro "cpp_workers% " p:term:arg b:term:arg : term =>
  `((⟨cpp_select% (parse $p $b),by
        constructor <;> first | rfl | decide | (intro t; cases t <;> rfl)⟩ : Checked $p $b))

variable {p : Program} {b : ABI}

def Checked.config (w : Checked p b) := (w.plan.layout b).source w.plan.start

def Checked.Correct (w : Checked p b) (f : Int → Int) (Q : Int → Prop) : Prop :=
  Verified p w.config (model f w.plan.start) (resources w.plan.id) (fun _ => Q)

theorem Checked.prove {f : Int → Int} {Q : Int → Prop} (w : Checked p b)
    (op : Operation p b.operation f) (closed : ∀ x, Fits x → Fits (f x))
    (first : Fits w.plan.start) (last : Q (iterate f (w.plan.layout b).count w.plan.start)) :
    w.Correct f Q :=
  verify (d:=w.plan.layout b) w.entry.initial first
    (method _ op closed) (fun _ _ => last)

def Checked.firstCall (w : Checked p b) : String :=
  match (w.config.scripts false ++ w.config.scripts true).head? with
  | some call => call.call.atLoc
  | none => w.plan.initLoc

open Lean Meta Elab Tactic in
@[tactic cppClient] def workerClient : Tactic := fun _ => focus do
  withMainContext do
    let_expr Checked.Correct p b w f _ := ← instantiateMVars (← getMainTarget)
      | throwUnsupportedSyntax
    let name ← whnf (← mkAppM ``ABI.operation #[b])
    let loc ← whnf (← mkAppM ``Checked.firstCall #[w])
    let mut choices := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || !d.type.isAppOf ``Operation then continue
      if ← isDefEq d.type (← mkAppM ``Operation #[p,name,f]) then
        choices := choices.push d.toExpr
    if choices.isEmpty then throwError "{loc}: missing protected operation {name}"
    let #[chosen] := choices
      | throwError "{loc}: ambiguous protected operation {name} ({choices.size} matches)"
    let spec ← Term.exprToSyntax chosen
    let eff ← Term.exprToSyntax (← whnf f)
    let job ← Term.exprToSyntax w
    evalTactic (← `(tactic| (
      refine Checked.prove (f := $eff) $job $spec ?closed ?first ?last
      case' closed => try first | assumption | (intros; cpp_range)
      case' first => try (unfold Fits; decide +kernel)
      case' last => try first | decide +kernel | rfl | cpp_range)))
    let plan ← mkAppM ``Checked.plan #[w]
    for g in ← getGoals do
      let tag := (← g.getTag).eraseMacroScopes
      let site ← if tag == `last then whnf (← mkAppM ``Plan.retLoc #[plan])
        else if tag == `first then whnf (← mkAppM ``Plan.initLoc #[plan]) else pure loc
      if let some pos := getStringValue? site then g.setTag (tag ++ Name.mkSimple pos)

end Theseus.Framework.Scoped
