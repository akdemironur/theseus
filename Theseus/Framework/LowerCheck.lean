import Theseus.Framework.LowerProof
import Theseus.Framework.Algorithm
import Theseus.Framework.Binding

/-! Two readers. The selection reader follows the native local and
expression paths. The lowering reader checks the raw binder scopes in
the typed input. They reconcile the loop condition's loaded declaration.
The full lowering check uses equality of the complete selected definition.
No expression is accepted on the basis of a spelling or a location alone. -/
namespace Theseus.Framework.Lower

def RValue.bound (ints : List Binder) (key : Option Binder) (field : Binder) :
    RValue → Bool
  | .literal _ n => decide (0 ≤ n ∧ n < 2^31)
  | .load _ (.localInt r) => decide (r.decl ∈ ints)
  | .load _ (.field _ r d) => decide (key = some r.decl ∧ d = field)

def Test.bound (t : Test) (ints : List Binder) (key : Option Binder) (field : Binder) : Bool :=
  t.lhs.bound ints key field && t.rhs.bound ints key field

def Fn.forIndex (f : Fn) := f.outer.toList.length

/-- Check every use against the declaration with the appropriate type
and structural path in its lexical environment. Parameter and included
field slots are raw Clang child slots. The induction variable cannot
escape to the fallback and the body temporary cannot enter the test. -/
def Fn.bound (f : Fn) (field : Binder) : Bool :=
  let key := if f.keyRef then some f.arg else none
  let params := if f.keyRef then [] else [f.arg]
  let body := f.outer.toList.map Init.decl ++ params
  let l := f.loop
  let loop := l.init.decl :: body
  let inside := l.temp.decl :: loop
  let path := [1,f.forIndex]
  decide (field.owner = "SearchKey" ∧ field.path = [1]) &&
  decide (f.arg.owner = f.key ∧ f.arg.path = [0]) &&
  f.outer.all (fun d => decide (d.decl.owner = f.key ∧ d.decl.path = [1,0,0]) &&
    d.val.bound params key field) &&
  decide (l.init.decl.owner = f.key ∧ l.init.decl.path = path ++ [0,0]) &&
  l.init.val.bound body key field &&
  l.test.bound loop key field && decide (l.tick.lhs.decl = l.init.decl) &&
  decide (l.temp.decl.owner = f.key ∧ l.temp.decl.path = path ++ [4,0,0]) &&
  l.temp.val.bound loop key field &&
  l.bypass.bound inside key field &&
  l.update.all (fun a => decide (a.lhs.decl ∈ inside) && a.rhs.bound inside key field) &&
  l.stop.bound inside key field && l.result.bound inside key field &&
  f.fallback.bound body key field

def Fn.condLoad (f : Fn) : Algorithm.Hole :=
  ⟨.more,[f.forIndex,1,0,0],f.loop.test.lhs.emit,0⟩

def Fn.schema (f : Fn) (field : Binder) : Algorithm.Schema :=
  let n := f.forIndex
  let locals := f.outer.toList.map (fun d => ([0,0],d.param)) ++
    [([n,0,0],f.loop.init.param),([n,1,1,0,0],f.loop.temp.param)]
  let slots : List Record := if f.keyRef then
    [{name := "SearchKey",fields := [⟨field.id,.int,false⟩]}] else []
  ⟨f.emit,locals,[],slots,[f.condLoad,⟨.advance,[n,1,2,0],f.loop.tick.emit,0⟩]⟩

structure Read where
  decl : Binder
  useSite : Occurrence
  position : Nat
  castSite : String
  loadSite : String
  deriving DecidableEq

/-- Read only the selected target definition, parameterized by the
native occurrence of the ordinary for. Its loop initializer and condition
must reference the very same int. -/
def selectionRead {p : Program} (root : Lean.Name) (d : Definition p) (pos index : Nat) :
    Option Read := do
  let n := Occurrence.Node.stmt d.fn.body
  let some (.stmt (.decl x _)) := n.atPath [index,0,0] | none
  let site := [index,1,0,0]
  let some (.expr (.cast i "LValueToRValue" (.var j id))) := n.atPath site | none
  guard (x.id == id && !x.isRef && x.ty == .int && i.ty == .int && j.ty == .int &&
    i.cat == .prvalue && j.cat == .lvalue)
  return ⟨⟨id,d.key,[1,index,0,0]⟩,⟨root,site⟩,pos,i.atLoc,j.atLoc⟩

def loweringRead (root : Lean.Name) (f : Fn) (pos : Nat) : Option Read := do
  let .load site (.localInt r) := f.loop.test.lhs | none
  guard (r.decl = f.loop.init.decl ∧ r.decl.owner = f.key)
  return ⟨r.decl,⟨root,[f.forIndex,1,0,0]⟩,pos,site,r.site⟩

/-- Both legal comparison orders must be present. The assignment order
is separate, fixed by the semantics of Plus. -/
structure Certificate (p : Program) (root : Lean.Name) (f : Fn) (field : Binder)
    (d : Definition p) (read : Read) (orders : List Order) : Prop where
  scopes : f.bound field = true
  complete : orders = [.left,.right]
  lookup : Binding.Holds p ⟨f.key,[f.emit],false⟩
  selection : Algorithm.Checked p (f.schema field)
  owner : d.key = f.key
  position : p.funcs[read.position]? = some d.fn
  native : selectionRead root d read.position f.forIndex = some read
  source : loweringRead root f read.position = some read

namespace Certificate

variable {p : Program} {root : Lean.Name} {f : Fn} {field : Binder} {d : Definition p}
  {row : Read} {orders : List Order}
  (c : Certificate p root f field d row orders)

include c

theorem selected : d.fn = f.emit := c.selection.selected d c.owner

def condition : Occurrence.At p ⟨root,f.condLoad.path⟩ d.key d.signature
    row.position (.expr f.condLoad.term) :=
  c.selection.atHole root d c.owner row.position c.position f.condLoad List.mem_cons_self

theorem order (ord : Order) : ord ∈ orders := by
  rw [c.complete]
  cases ord <;> simp

/-- Post-dispatch entry. The supplied memory includes the parameter
scope. The caller suffix and result stack are empty. -/
def start (fn : Func) (m : Memory) : State :=
  .live [.exec fn.body, .endCall fn.name fn.result] [] m

theorem entry (m : Memory) : start d.fn m = (f.entry m).image := by rw [c.selected]; rfl

theorem simulate {n : Nat} {m : Memory} {out : Config} (h : Flat m)
    (path : Prefix n (f.entry m) out) :
    Steps p .all n (start d.fn m) out.image ∧
    Ledger.Walk p .all (start d.fn m) [] out.image := by
  rw [c.entry]
  have sim := path.simulate p h
  exact ⟨sim.1,sim.2.1⟩

theorem safe {m : Memory} (h : Flat m)
    (safe : ∀ fault, ¬ Reaches p .all (start d.fn m) (.final (.fault fault))) (fault : Fault)
    (n : Nat) : ¬ Prefix n (f.entry m) (.final (.fault fault)) :=
  fun path => safe fault (c.simulate h path).2.reaches

theorem partialPost {m : Memory} (h : Flat m) {P : Int → Prop}
    (post : ∀ v, Reaches p .all (start d.fn m) (.final (.normal v)) → P v)
    {v : Int} {n : Nat} (path : Prefix n (f.entry m) (.final (.normal v))) : P v :=
  post v (c.simulate h path).2.reaches

end Certificate
end Theseus.Framework.Lower
