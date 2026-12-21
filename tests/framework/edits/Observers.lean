import Accumulator
import OwnerDestroy
import Compare

/-! Public-development observer obligations, separately composed at the
    two native imports and their edited versions. A read exposes its exact
    location and type. The returned pointer carries no extra ownership. -/
namespace Observers
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Theseus.Framework.Binding

def oldB := cpp_select% (select Pair.b_declarations (.method "OwnerCell" "get")
  (some "int *() const noexcept"))
def editedFieldA := cpp_select% (field Pair.editA_declarations "Accumulator" "value")
def editedFieldB := cpp_select% (field Pair.editB_declarations "OwnerCell" "ptr")

def returned (fn : Func) : Option Expr :=
  match (Occurrence.Node.stmt fn.body).atPath [0,0,0] with
  | some (.expr e) => some e
  | _ => none

structure Getter where
  owner : String
  record : Record
  member : Param
  call : Read
  fn : Func
  expr : Expr
  fields : record.fields = [member]
  one : call.functions = [fn]
  plain : isVirtual call.key = false
  shape : fn = ⟨call.key,[⟨"this",.ptr (.record owner),false⟩],member.ty,
    .seq [.block [.ret (some expr)]],true⟩

def a : Getter :=
  ⟨Accumulator.cls,Accumulator.valueDef.layout.record,Accumulator.valueDef.field,
    read Pair.a Accumulator.getDef.key,Accumulator.getDef.fn,Accumulator.getExpr,
    rfl,rfl,rfl,rfl⟩

def b : Getter :=
  ⟨OwnerDestroy.dropB.owner,OwnerDestroy.ptrB.layout.record,OwnerDestroy.ptrB.field,
    read Pair.b oldB.key,oldB.fn,(returned oldB.fn).get (by rfl),rfl,rfl,rfl,rfl⟩

/-- Keep both the source-level query result and the actual ordered table
    read. A stale body, another same-key row or a layout change invalidates
    the corresponding evidence. -/
structure Selected (g : Getter) {p : Program} (d : Definition p) (f : Framework.Member p) : Prop where
  key : d.key = g.call.key
  fn : d.fn = g.fn
  binding : Holds p g.call
  owner : f.layout.owner = g.owner
  layout : f.layout.record = g.record
  unique : p.records.filter (·.name == g.owner) = [g.record]
  slot : f.slot = 0
  member : f.field = g.member

variable {g : Getter} {p : Program} {d : Definition p} {f : Framework.Member p}
  {m : Memory} {addr : Addr} {block : Block} {v : Value}

def Selected.atReturn (selected : Selected g d f) {pos : Nat}
    (position : p.funcs[pos]? = some d.fn) (root : Lean.Name) :
    Occurrence.At p ⟨root,[0,0,0]⟩ d.key d.signature pos (.expr g.expr) where
  decl := d
  spelling := rfl
  selected := position
  signature := rfl
  resolves := by rw [selected.fn,g.shape]; rfl

theorem Selected.lookup (selected : Selected g d f) :
    p.funcs.find? (·.name == d.key) = some ⟨d.key,[⟨"this",.ptr (.record g.owner),false⟩],
      g.member.ty,.seq [.block [.ret (some g.expr)]],true⟩ := by
  rw [selected.key,selected.binding.first,g.one,g.shape]
  rfl

abbrev ReadAt (p : Program) (g : Getter) (m : Memory) (a : Addr) (v : Value) :=
  Eval p g.expr (Method.body g.owner a .none m) v (Method.body g.owner a .none m)

theorem Selected.observe (selected : Selected g d f)
    (direct : Method.Direct m addr block g.owner) (live : block.phase = .live)
    (load : ReadAt p g m addr v) : Method.Observation p m addr d.key .none v :=
  Method.observe direct (.inl live) trivial (selected.key.symm ▸ g.plain) selected.lookup load

variable {site : Accumulator.Site} {n : Int} {s : Unique.Site} {q : Unique.Point}

theorem loadA (ready : Accumulator.Ready m site n) :
    ReadAt p a m site.loc (.num n) :=
  eval_read (Eval.member (ready.direct.self trivial) ready.field)
    (Method.slot ready.slot) (by simp)

theorem directB (ready : OwnerDestroy.Ready m s q) :
    Method.Direct m s.loc ((OwnerDestroy.cell s).header .live) b.owner :=
  ⟨ready.nz,ready.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,ready.field.runtime⟩

theorem memberB (ready : OwnerDestroy.Ready m s q) :
    (Method.body b.owner s.loc .none m).member (.loc s.loc) b.member.id = .ok (.loc s.field) :=
  (directB ready).inside.member (f := ⟨b.member.id,false,some s.field,0⟩) rfl rfl

theorem loadB (ready : OwnerDestroy.Ready m s q) :
    ReadAt p b m s.loc (Unique.ptr q) :=
  eval_read (Eval.member ((directB ready).self trivial) (memberB ready))
    (Method.slot ready.field) (Unique.ptr_readable q)

/-- Caller state, storage identity, target validity and aliasing are
    retained. The only new block is the expired synthetic receiver. -/
theorem kept (m : Memory) : Changes m (Method.padded m 1) 1 (fun _ => False) :=
  Changes.holes m 1 _

theorem preserveA (support : Accumulator.Supports m site) :
    Accumulator.Supports (Method.padded m 1) site :=
  support.preserve (kept m) id

theorem preserveB (support : OwnerDestroy.Supports m s q) :
    OwnerDestroy.Supports (Method.padded m 1) s q := by
  have same := (kept m).same
  obtain ⟨v,present⟩ := support.member
  have bound : s.member < m.blocks.size := (Array.getElem?_eq_some_iff.mp present).choose
  exact ⟨support.nz,support.before,
    (same _ (Nat.lt_trans support.before bound) id).trans support.header,
    ⟨v,(same _ bound id).trans present⟩,support.target.transport (fun _ _ lt => same _ lt id)⟩

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

/-- Keep the actual endpoint in addition to the public change relation.
    The continuation, argument order and caller stack are all open. -/
def Open (p : Program) (name : String) (m : Memory) (addr : Addr) (v : Value)
    (P : GName → Assertion) (support : Memory → Prop) : Prop :=
  ∀ γ i order stack vs k, gather order stack = (.ptr addr :: [],vs) →
    Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.invoke i name order :: k) stack m)
      m (P γ) k vs (fun e out word => iprop(⌜e = .value v ∧ word = [] ∧
        out = Method.padded m 1 ∧ support out ∧ Changes m out 1 (fun _ => False)⌝ ∗ P γ))

theorem lift {name : String} {P : GName → Assertion} {support : Memory → Prop} {valid : Prop}
    (inspect : ∀ γ, iprop(heap γ m ∗ P γ ⊢ ⌜valid⌝))
    (run : valid → Method.Observation p m addr name .none v)
    (runtime : valid → m.constantFloor = none)
    (preserve : support (Method.padded m 1)) :
    Open p name m addr v P support := by
  intro γ i order stack vs k args ordinary room
  apply Rule.inspect (inspect γ)
  intro ready
  refine Rule.lift (exit := .value v) (out := Method.padded m 1)
    (run ready i order stack vs k args ordinary room) ?_
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply heap.transport (out := Method.padded m 1) _ (runtime ready) $$ W
    intro j block hb
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb
  ipureintro
  exact ⟨rfl,rfl,rfl,preserve,kept m⟩

def GoalA (p : Program) (name : String) : Prop :=
  ∀ m site n, Accumulator.Supports m site → Accumulator.Bound n →
    Open p name m site.loc (.num n) (fun γ => Accumulator.own γ site n)
      (fun out => Accumulator.Supports out site)

def GoalB (p : Program) (name : String) : Prop :=
  ∀ m s (h : Unique.Holding), OwnerDestroy.Supports m s (Unique.targetOf h) →
    Open p name m s.loc (Unique.ptr (Unique.targetOf h))
      (fun γ => tickets γ (OwnerDestroy.resources s h))
      (fun out => OwnerDestroy.Supports out s (Unique.targetOf h))

theorem GoalA.toGet {name : String} (proved : GoalA p name) :
    Accumulator.Get p name Accumulator.concrete := by
  intro γ m site n i k vs support range ordinary room
  have rule := proved m site n support range γ i [0] (.ptr site.loc :: vs) vs k rfl ordinary room
  refine rule.consequence (by dsimp only [Accumulator.concrete]; iintro X; iexact X) ?_
  intro e out word
  dsimp only [Accumulator.result,Accumulator.concrete]
  iintro ⟨%result,X⟩
  iframe X
  ipureintro
  exact ⟨result.1,result.2.1,range,result.2.2.2⟩

/-- The original function is still first, so checking only the lookup
    result would miss this new competitor. -/
theorem duplicate :
    let p := {Pair.editB with funcs := Pair.editB.funcs ++ [Pair.Edits.getB.fn]}
    p.funcs.find? (·.name == b.call.key) = some b.fn ∧ ¬ Holds p b.call := by
  refine ⟨rfl,fun h => ?_⟩
  have bad : 2 = 1 := congrArg List.length h.rows
  contradiction

/-- Changing a return statement under the original signature is also
    rejected. The negative control mutates only the selected table row. -/
theorem stale :
    let fn := {Pair.Edits.getA.fn with body := Stmt.skip}
    let p := {Pair.editA with funcs := Pair.editA.funcs.set 2 fn}
    p.funcs.find? (·.name == a.call.key) = some fn ∧ ¬ Holds p a.call := by
  refine ⟨rfl,fun h => ?_⟩
  have bad := congrArg (fun row => row.map Func.body) h.first
  change some Stmt.skip = some a.fn.body at bad
  cases bad

/- These are checks of the separate assembly steps. No specialized rule
   for either program is exported to the incremental proof. -/
example : Occurrence.At Pair.editA ⟨``Pair.editA,[0,0,0]⟩ Pair.Edits.getA.key
    Pair.Edits.getA.signature 2 (.expr a.expr) := by
  have sel : Selected a Pair.Edits.getA editedFieldA :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact sel.atReturn Pair.Edits.retained.2.1 _

example : Occurrence.At Pair.editB ⟨``Pair.editB,[0,0,0]⟩ Pair.Edits.getB.key
    Pair.Edits.getB.signature 2 (.expr b.expr) := by
  have sel : Selected b Pair.Edits.getB editedFieldB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  exact sel.atReturn Pair.Edits.retained.2.2.2.1 _

example : GoalA Pair.a Accumulator.getDef.key := by
  have sel : Selected a Accumulator.getDef Accumulator.valueDef :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

example : GoalA Pair.editA Pair.Edits.getA.key := by
  have sel : Selected a Pair.Edits.getA editedFieldA :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m site n support _
  exact lift (valid := Accumulator.Ready m site n) (fun γ => support.read)
    (fun ready => sel.observe ready.direct rfl (loadA ready))
    (fun ready => ready.direct.runtime) (preserveA support)

example : GoalB Pair.b oldB.key := by
  have sel : Selected b oldB OwnerDestroy.ptrB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

example : GoalB Pair.editB Pair.Edits.getB.key := by
  have sel : Selected b Pair.Edits.getB editedFieldB :=
    ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro m s h support
  exact lift (valid := OwnerDestroy.Ready m s (Unique.targetOf h)) (fun γ => support.read)
    (fun ready => sel.observe (directB ready) rfl (loadB ready))
    (fun ready => ready.field.runtime) (preserveB support)

#print axioms Selected.atReturn
#print axioms Selected.lookup
#print axioms Selected.observe
#print axioms loadA
#print axioms directB
#print axioms memberB
#print axioms loadB
#print axioms preserveA
#print axioms preserveB
#print axioms lift
#print axioms GoalA.toGet
#print axioms duplicate
#print axioms stale
end
end Observers
