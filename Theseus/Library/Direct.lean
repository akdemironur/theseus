import Theseus.Library.Method
import Theseus.Logic.GuardLocal

/-! Non-base class objects without array indirection. Field selection is
available during construction too. Invocation here requires an object
which is live or already running its destructor. -/
namespace Theseus.Library.Method
open Logic Logic.Indexed

structure Direct (m : Memory) (a : Addr) (b : Block) (cls : String) : Prop where
  nz : a.block ≠ 0
  present : m.blocks[a.block]? = some (some b)
  bound : a.index < b.size
  ty : b.ty = some (.record cls)
  active : b.phase = .live ∨ b.phase = .destroying ∨ b.phase = .constructing
  elems : b.elements = none
  derived : b.derivedRoot = none
  site : b.arraySite = none
  runtime : m.constantFloor = none

variable {m out : Memory} {a d : Addr} {b : Block} {cls fn id : String}
  {p : Program} {arg : Arg} {f : Member}

namespace Direct

theorem transport (h : Direct m a b cls) (same : out.blocks[a.block]? = m.blocks[a.block]?)
    (rt : out.constantFloor = none) : Direct out a b cls :=
  {h with present := same.trans h.present, runtime := rt}

theorem inside (h : Direct m a b cls) : Direct (body cls a arg m) a b cls :=
  h.transport (prior (Array.getElem?_eq_some_iff.mp h.present).choose) (Method.runtime h.runtime)

theorem element (h : Direct m a b cls) : m.element a = .ok b := by
  simp [Memory.element,Memory.storageAt,h.nz,h.present,h.bound]

theorem address (h : Direct m a b cls) : m.address (.loc a) = .ok (.ptr a) := by
  simp [Memory.address,h.element,h.site,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordAt (h : Direct m a b cls) : m.recordAt a = .ok (a,b) := by
  rcases h.active with phase|phase|phase <;>
    simp [Memory.recordAt,h.element,phase,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure] <;>
    exact ⟨rfl,rfl⟩

theorem receiver (h : Direct m a b cls) : m.receiver (.ptr a) = .ok (a,b) := by
  simp [Memory.receiver,Memory.deref,h.element,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact h.recordAt

theorem mostDerived (h : Direct m a b cls) : m.mostDerived (.ptr a) = .ok (.loc a) := by
  simp [Memory.mostDerived,h.receiver,h.derived,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (h : Direct m a b cls) (ok : b.phase = .live ∨ b.phase = .destroying) :
    m.checkCall (.loc a) = .ok () := by
  simp only [Memory.checkCall,Memory.receiver,h.recordAt,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rcases ok with phase|phase <;> rw [phase] <;> rfl

theorem recordName (h : Direct m a b cls) : m.recordName (.ptr a) = .ok cls := by
  simp [Memory.recordName,h.receiver,h.ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem designate (h : Direct m a b cls) : m.designate (.ptr a) = .ok (.loc a) := by
  simp only [Memory.designate,Memory.deref,h.element,h.elems,h.ty,Bind.bind,Except.bind]
  rcases h.active with phase|phase|phase <;> rw [phase] <;> rfl

theorem member (h : Direct m a b cls) (found : b.fields.find? (·.id == id) = some f)
    (binding : f.binding = some d) : m.member (.loc a) id = .ok (.loc d) := by
  simp [Memory.member,h.recordAt,found,binding,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem self {i j k : Info} (h : Direct m a b cls) (distinct : arg.distinct) :
    Eval p (.unary i "*" false (.cast j "LValueToRValue" (.var k "this")))
      (body cls a arg m) (.loc a) (body cls a arg m) := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  obtain ⟨_,name,read⟩ := Method.receiver (cls := cls) (a := a) (m := m) distinct (by omega)
  exact Eval.dereference (Eval.cast (Eval.var name) (by decide) read) h.inside.designate

end Direct

def Observation (p : Program) (m : Memory) (a : Addr) (fn : String) (arg : Arg)
    (v : Value) : Prop :=
  ∀ (i : Info) (order : List Nat) (stack vs : Stack) (k : Code),
    gather order stack = (.ptr a :: arg.values,vs) → Object.Ordinary k →
    m.blocks.size + arg.cost ≤ 2^31 →
    To p (.live (.invoke i fn order :: k) stack m)
      (.live k (v :: vs) (padded m arg.cost))

theorem observe {result : Ty} {e : Expr} {v : Value} (h : Direct m a b cls)
    (ok : b.phase = .live ∨ b.phase = .destroying) (valid : arg.valid m)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) = some ⟨fn,⟨"this",.ptr (.record cls),false⟩ ::
      arg.params,result,.seq [.block [.ret (some e)]],true⟩)
    (eval : Eval p e (body cls a arg m) v (body cls a arg m)) :
    Observation p m a fn arg v := by
  intro i order stack vs k hd phase space
  refine (enter_checked (arg := arg) plain defn (phase _ _) h.runtime space valid
    h.mostDerived (h.checkCall ok) h.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ((Arguments.ret eval).trans ?_))
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (frame cls a arg m)) rfl rfl ?_
  exact leave.trans (Segment.one rfl rfl)

end Theseus.Library.Method
