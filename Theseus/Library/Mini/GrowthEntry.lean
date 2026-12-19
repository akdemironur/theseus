import Theseus.Library.Mini.Growth
import Theseus.Library.Mini.Construct
import Theseus.Library.Mini.PlanOwnership

/-! Entry of the checked growth constructor. Both argument orders share
one destination and bind the plan by reference and capacity by value. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {ref bound : Expr}

def initial (g : Growth) : State := ⟨g.r,0,[],g.cap⟩
def stage (g : Growth) (j : Nat) := g.f.stage g.initial j
def self (g : Growth) : Addr := ⟨g.f.bs.size+5,0⟩
def arg (g : Growth) : Addr := ⟨g.f.bs.size+6,0⟩
def scope (g : Growth) : Scope :=
  {names := [("d11",g.arg),("d10",g.r.loc),("this",g.self)]
   owned := [g.arg.block,g.self.block]}
def frame (g : Growth) (j : Nat) : Memory :=
  let m := g.stage j
  ⟨(m.blocks.push (some (Method.self cls g.f.site.loc))).push
    (some (Method.param .int (.num g.cap))),g.scope :: m.scopes⟩
def endCtor (g : Growth) (i : Info) (k : Code) :=
  Instr.endCall tableCtorName .void :: .drop :: g.f.next i k

theorem nonzero (plan : PlanAt g.f.before g.r b) : g.f.bs.size ≠ 0 := by
  have lt : g.r.root < g.f.bs.size := (Array.getElem?_eq_some_iff.mp plan.layout.direct.present).choose
  omega

@[simp] theorem size (g : Growth) (j : Nat) :
    (g.frame j).blocks.size = g.f.bs.size+7 := by simp [frame,stage,Fresh.size]

theorem prior {j a : Nat} (lt : a < g.f.bs.size+5) :
    (g.frame j).blocks[a]? = (g.stage j).blocks[a]? := by
  simp only [frame,stage,Array.getElem?_push,Array.size_push,Fresh.size]
  repeat' first | rfl | omega | split

theorem earlier (g : Growth) (j a : Nat) (lt : a < g.f.bs.size) :
    (g.frame j).blocks[a]? = g.f.bs[a]? :=
  (prior (by omega)).trans (g.f.prior _ _ _ lt)

theorem root (plan : PlanAt g.f.before g.r b) (j : Nat) :
    Method.Direct (g.frame j) g.f.site.loc (g.f.site.header .constructing) cls :=
  (g.f.root g.initial j (nonzero plan) plan.destroyed.runtime).transport
    (prior (by simp [Fresh.site,Site.loc])) plan.destroyed.runtime

theorem entry (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) :
    enterFunction p tableCtorName [.ptr g.f.site.loc,.loc g.r.loc,.num g.cap]
        (.drop :: g.f.next i k) vs g.f.started =
      .ok (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
  have rt := plan.destroyed.runtime
  have obj := g.f.root g.initial 0 (nonzero plan) rt
  have runtime : g.f.started.inConstant = false := by
    have ok : g.f.started.constantFloor = none := rt
    simp [Memory.inConstant,ok]
  let one := Method.frame cls g.f.site.loc .none g.f.started
  let two := Method.frame cls g.f.site.loc (.record "d10" planCls g.r.loc) g.f.started
  have count : g.f.started.blocks.size = g.f.bs.size+5 := g.f.size g.initial 0
  have first : bindParam g.f.started.enter ⟨"this",.ptr ty,false⟩ (.ptr g.f.site.loc) =
      .ok one := by
    have small : ¬ g.f.started.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,Memory.enter,small,Bind.bind,Except.bind,
      Pure.pure,Except.pure]
    rfl
  have old := g.f.prior_plan g.initial plan.layout 0
  have dest : one.element g.r.loc = .ok (g.r.header .live) :=
    (old.direct.transport (out := one) (Method.prior (cls := cls) (a := g.f.site.loc)
      (arg := .none) (Array.getElem?_eq_some_iff.mp old.direct.present).choose) rt).element
  have second : bindParam one ⟨"d10",planTy,true⟩ (.loc g.r.loc) = .ok two := by
    simp [bindParam,Memory.bind,dest,Bind.bind,Except.bind]
    rfl
  have third : bindParam two ⟨"d11",.int,false⟩ (.num g.cap) = .ok (g.frame 0) := by
    have room' : two.blocks.size = g.f.started.blocks.size+1 := by
      simp [two,Method.frame,Method.Arg.attach]
    have small : ¬ two.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,small,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [room']
    simp only [two,Method.frame,Method.scope,Method.Arg.names,Method.Arg.attach,count]
    rfl
  have name : g.f.started.recordName (.ptr g.f.site.loc) = .ok cls := obj.recordName
  simp [enterFunction,Source.table_def link,Source.tableCtor,Source.receiver,runtime,name,
    List.foldlM,first,second,third,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

theorem launch (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+7 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
  have obj := g.f.root g.initial 0 (nonzero plan) plan.destroyed.runtime
  have body : constructorBody p i tableCtorName Source.record (.loc g.f.site.loc)
      [.loc g.r.loc,.num g.cap] vs (g.f.next i k) g.f.started =
      .ok (.live (.exec Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0)) := by
    change (g.f.started.address (.loc g.f.site.loc)).bind (fun ptr =>
      enterFunction p tableCtorName [ptr,.loc g.r.loc,.num g.cap] (.drop :: g.f.next i k)
        vs g.f.started) = _
    have address : g.f.started.address (.loc g.f.site.loc) = .ok (.ptr g.f.site.loc) := obj.address
    rw [address]
    exact entry link plan room
  refine (RecordLocal.beginCtor (id := g.f.id) (cls := cls) (g.f.reserve (by omega))).trans ?_
  refine Initializer.two reference count ?_
  intro order args hd
  change constructObject p i tableCtorName order (.initLocal i g.f.binding g.f.site.loc :: k)
    args g.f.destination false = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link,hd]
  change checked i ((g.f.destination.beginRecord Source.record.fields (some ty) p.records none
    none false (some g.f.site.loc)).bind (fun result => constructorBody p i tableCtorName Source.record
      result.2 [.loc g.r.loc,.num g.cap] vs (.register dtorName result.2 ::
        .initLocal i g.f.binding g.f.site.loc :: k) result.1)) = _
  rw [Fresh.beginRecord (nonzero plan) (by omega)]
  exact congrArg (checked i) body

end Theseus.Library.Mini.Growth
