import Theseus.Framework.Occurrence
import Theseus.Semantics

/-! One keyed read of the imported program. The machine uses both first
    match and an existential query over the function list. Retain all
    matches in order, including the empty list. A positive read includes
    the body, not just its signature. -/
namespace Theseus.Framework.Binding

structure Read where
  key : String
  functions : List Func
  constant : Bool

def read (p : Program) (key : String) : Read :=
  ⟨key,p.funcs.filter (·.name == key),p.constantFns.contains key⟩

structure Holds (p : Program) (r : Read) : Prop where
  rows : p.funcs.filter (·.name == r.key) = r.functions
  constant : p.constantFns.contains r.key = r.constant

variable {p q : Program} {r : Read} {f : Func}

theorem fresh (p : Program) (key : String) : Holds p (read p key) := ⟨rfl,rfl⟩

theorem Holds.exactRead (h : Holds p r) : read p r.key = r := by
  unfold read
  rw [h.rows,h.constant]

theorem Holds.first (h : Holds p r) :
    p.funcs.find? (·.name == r.key) = r.functions.head? := by
  rw [← h.rows,List.head?_filter]

theorem Holds.barrier (h : Holds p r) :
    p.funcs.any (fun fn => fn.name == r.key && fn.nonThrowing) =
      r.functions.any Func.nonThrowing := by
  rw [← h.rows,List.any_filter]

theorem Holds.absent (h : Holds p r) (empty : r.functions = []) :
    p.funcs.find? (·.name == r.key) = none ∧
    p.funcs.any (fun fn => fn.name == r.key && fn.nonThrowing) = false := by
  rw [h.first,h.barrier,empty]
  exact ⟨rfl,rfl⟩

def Holds.selected (h : Holds p r) (one : r.functions = [f]) : Definition p :=
  ⟨r.key,f,by rw [h.first,one]; rfl⟩

theorem Holds.unique (h : Holds p r) (one : r.functions = [f])
    {g : Func} (member : g ∈ p.funcs) (name : g.name = r.key) : g = f := by
  have mem : g ∈ p.funcs.filter (·.name == r.key) :=
    List.mem_filter.mpr ⟨member,by simp [name]⟩
  rw [h.rows,one] at mem
  exact List.mem_singleton.mp mem

/-- Equality of the relevant read suffices for these specific machine
    operations, independent of every unrelated sibling in the program.
    A shifted body still needs a simulation of its instructions. -/
theorem Holds.methodEq (s : Holds p r) (t : Holds q r) :
    isMethod p r.key = isMethod q r.key := by
  unfold isMethod
  rw [s.first,t.first]

private theorem Holds.enterEq (s : Holds p r) (t : Holds q r)
    (args : Stack) (k : Code) (vs : Stack) (m : Memory) (setup : Code) :
    enterFunction p r.key args k vs m setup = enterFunction q r.key args k vs m setup := by
  unfold enterFunction
  rw [s.first,t.first,s.constant,t.constant]

private theorem Holds.destroyEq (s : Holds p r) (t : Holds q r)
    (obj : Value) (k : Code) (vs : Stack) (m : Memory) :
    destroyObject p r.key obj k vs m = destroyObject q r.key obj k vs m := by
  simp only [destroyObject,s.barrier,t.barrier,s.enterEq t]

/-- The actual dispatch instruction has the same successors in either
    program. This does not assert anything about executing their bodies. -/
theorem Holds.destroyStep (s : Holds p r) (t : Holds q r)
    (mode : Policy) (obj : Value) (k : Code) (vs : Stack) (m : Memory) (u : State) :
    Step p mode (.live (.destroy r.key obj :: k) vs m) u ↔
    Step q mode (.live (.destroy r.key obj :: k) vs m) u := by
  have forward {p q : Program} (hp : Holds p r) (hq : Holds q r)
      (step : Step p mode (.live (.destroy r.key obj :: k) vs m) u) :
      Step q mode (.live (.destroy r.key obj :: k) vs m) u := by
    cases step with
    | destroy auto =>
      cases auto with
      | ordinary ok => rw [hp.destroyEq hq]; exact .destroy (.ordinary ok)
      | missing owed => exact .destroy (.missing owed)
  exact ⟨forward s t, forward t s⟩

/-- The same layout, call and ABI observations are consumed together.
    This describes a named, defined destructor. Implicit destruction,
    missing keys and missing functions are distinct cases. -/
structure Destructor where
  owner : String
  record : Record
  call : Read
  fn : Func
  named : record.dtor = some call.key
  nonemptyKey : call.key.isEmpty = false
  one : call.functions = [fn]
  receiver : fn.params = [⟨"this", .ptr (.record owner), false⟩]

structure Destructor.In (d : Destructor) (p : Program) (recordPos funcPos : Nat) : Prop where
  layout : p.records.filter (·.name == d.owner) = [d.record]
  recordAt : p.records[recordPos]? = some d.record
  fnAt : p.funcs[funcPos]? = some d.fn
  binding : Holds p d.call

namespace Destructor
variable {d : Destructor} {i j i' j' : Nat}

def signature (d : Destructor) : Signature :=
  ⟨d.fn.params.map (fun x => (x.ty,x.isRef)),d.fn.result,d.fn.nonThrowing,d.call.constant⟩

def In.layoutOf (h : d.In p i j) : Layout p :=
  ⟨d.owner,d.record,by rw [← List.head?_filter,h.layout]; rfl⟩

def In.atBody (h : d.In p i j) {o : Occurrence} {n : Occurrence.Node}
    (path : (Occurrence.Node.stmt d.fn.body).atPath o.path = some n) :
    Occurrence.At p o d.call.key d.signature j n where
  decl := h.binding.selected d.one
  spelling := rfl
  selected := h.fnAt
  signature := by
    unfold Definition.signature Holds.selected Destructor.signature
    simp only [h.binding.constant]
  resolves := path

/-- Recover the exact call shape used by Direct.destroy and OneField.enter,
    keeping the selected body as an input to the execution proof. -/
theorem In.voidCall (h : d.In p i j) (result : d.fn.result = .void)
    (barrier : d.fn.nonThrowing = true) :
    p.funcs.find? (·.name == d.call.key) =
      some ⟨d.call.key,[⟨"this",.ptr (.record d.owner),false⟩],.void,d.fn.body,true⟩ := by
  have name : d.fn.name = d.call.key := (h.binding.selected d.one).name
  rw [h.binding.first,d.one,← result,← barrier,← d.receiver]
  exact congrArg some (by rw [← name])

theorem In.choice (h : d.In p i j) :
    p.funcs.any (fun fn => fn.name == d.call.key && fn.nonThrowing) = d.fn.nonThrowing := by
  rw [h.binding.barrier,d.one]
  simp

theorem In.resume (s : d.In p i j) (t : d.In q i' j')
    (obj : Value) (k : Code) (vs : Stack) (m : Memory) :
    destroyObject p d.call.key obj k vs m = destroyObject q d.call.key obj k vs m :=
  s.binding.destroyEq t.binding obj k vs m

end Destructor
end Theseus.Framework.Binding
