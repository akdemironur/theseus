import Theseus.Library.Mini.GrowthEntry
import Theseus.Library.Mini.Access

/-! The private constructor initializes null data and a positive capacity
before the allocation hook. This is a constructing record, not yet a
usable vector or a destination for a vector destructor. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

variable {p : Program} {g : Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Budget} {m : Memory}

abbrev inside (g : Growth) := (g.frame 4).enter

theorem init (u : Column) (plan : PlanAt g.f.before g.r b) :
    (g.frame (u.number-1)).initField (.loc g.f.site.loc) u.field (u.value g.initial) =
      .ok (g.frame u.number) := by
  let m := g.frame (u.number-1)
  have elem : m.element g.f.site.loc = .ok (g.f.site.header .constructing) :=
    (root plan _).element
  have select : m.member (.loc g.f.site.loc) u.field.id = .ok (.loc (u.addr g.f.site)) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    cases u <;> rfl
  have pres : m.blocks[(u.addr g.f.site).block]? = some (some (u.pending g.f.site)) := by
    cases u <;> simp only [m,frame,stage,Fresh.stage,Fresh.objects,Column.addr,Column.number,
      Fresh.site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have pending : m.element (u.addr g.f.site) = .ok (u.pending g.f.site) := by
    simp only [Memory.element,Memory.storageAt,pres,u.nz,↓reduceIte]
    rfl
  have put : m.initScalar (u.addr g.f.site) (u.value g.initial) = .ok (g.frame u.number) := by
    simp only [Memory.initScalar,pending,Bind.bind,Except.bind,Pure.pure,Except.pure]
    have ok : (u.addr g.f.site).index = 0 ∧ (u.pending g.f.site).size = 1 ∧
        (u.pending g.f.site).phase = .reserved ∧ (u.pending g.f.site).scalarPrefix = none :=
      ⟨rfl,rfl,rfl,rfl⟩
    rw [ite_eq_left ok]
    cases u <;> simp (disch := omega) [m,frame,stage,Fresh.stage,Fresh.objects,
      Column.addr,Column.number,Fresh.site,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl
  change m.initField _ _ _ = _
  cases u <;> simp only [Memory.initField,select,put,Bind.bind,Except.bind] <;> rfl

theorem receiver (g : Growth) (j : Nat) :
    (g.frame j).blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc)) := by
  simp only [frame,self,stage,Fresh.size,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem capacity (g : Growth) (j : Nat) :
    (g.frame j).blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap))) := by
  simp only [frame,arg,stage,Fresh.size,Array.getElem?_push,Array.size_push]
  rfl

theorem loadReceiver (present : m.blocks[g.self.block]? = some (some (Method.self cls g.f.site.loc))) :
    m.load (.loc g.self) = .ok (.ptr g.f.site.loc) := by
  have nz : g.self.block ≠ 0 := by simp [self]
  simp only [Memory.load,Memory.element,Memory.storageAt,nz,present,↓reduceIte]
  rfl

theorem readCapacity (pos : String) (name : m.lookup "d11" = .ok (.loc g.arg))
    (present : m.blocks[g.arg.block]? = some (some (Method.param .int (.num g.cap))))
    (rt : m.constantFloor = none) :
    Eval p (Source.readVar pos "d11") m (.num g.cap) m := by
  have slot : Slot m g.arg (Method.param .int (.num g.cap)) 0 .int .live (.num g.cap) :=
    ⟨by simp [arg],present,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
  exact eval_read (Eval.var name) slot (by intro bad; cases bad)

theorem owner (plan : PlanAt g.f.before g.r b) (j : Nat) :
    fieldOwner (g.frame j) none = .ok (.loc g.f.site.loc) := by
  have look : (g.frame j).lookup "this" = .ok (.loc g.self) := rfl
  simp only [fieldOwner,look,loadReceiver (receiver _ j),Memory.deref,
    (root plan j).element,Bind.bind,Except.bind]
  rfl

theorem fields (plan : PlanAt g.f.before g.r b) :
    To p (.live (.exec Source.tableCtor.body :: k) vs (g.frame 0))
      (.live (Source.tableBody.map Instr.exec ++ .leave :: k) vs g.inside) := by
  have rt := plan.destroyed.runtime
  have name : (g.frame 0).lookup "d10" = .ok (.loc g.r.loc) := rfl
  have original : PlanAt (g.frame 0) g.r b :=
    plan.transport (fun j _ lt => g.earlier 0 j lt) rt
  have alloc : Exec p (.fieldInit Source.plan
      (Source.addr "52:43" planTy (Source.variableAt "52:44" "d10" planTy)))
      (g.frame 0) (g.frame 1) :=
    Initializer.scalar (Object.addressOf (Eval.var name) original.layout.direct.address)
      rfl (fun _ _ => rfl) (owner plan 0) (init .plan plan)
  have data : Exec p (.fieldInit Source.data (Source.null "52:53" tableTy))
      (g.frame 1) (g.frame 2) :=
    Initializer.scalar (Eval.cast Eval.lit (by decide) rfl) rfl (fun _ _ => rfl)
      (owner plan 1) (init .data plan)
  have count : Exec p (.fieldInit Source.count (.lit (Source.info "52:65") 0))
      (g.frame 2) (g.frame 3) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (owner plan 2) (init .count plan)
  have cap : Exec p (.fieldInit Source.capacity (Source.readVar "52:73" "d11"))
      (g.frame 3) (g.frame 4) :=
    Initializer.scalar (readCapacity _ rfl (g.capacity 3) rt) rfl (fun _ _ => rfl)
      (owner plan 3) (init .capacity plan)
  exact Arguments.seq.trans ((alloc _ _).trans ((data _ _).trans ((count _ _).trans
    ((cap _ _).trans Arguments.block))))

theorem active (plan : PlanAt g.f.before g.r b) :
    VectorAt g.inside g.f.site g.initial .constructing := by
  have slot (u : Column) : Slot g.inside (u.addr g.f.site) (u.image g.f.site g.initial) 0
      u.field.ty .live (u.value g.initial) := by
    refine ⟨u.nz _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _,plan.destroyed.runtime⟩
    cases u <;> simp only [inside,Memory.enter,frame,stage,Fresh.stage,Fresh.objects,Column.addr,
      Column.number,Fresh.site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  have direct := (root plan 4).transport (out := g.inside) rfl plan.destroyed.runtime
  exact ⟨⟨direct,⟨_,(slot .plan).present⟩,⟨_,(slot .data).present⟩,
    ⟨_,(slot .count).present⟩,⟨_,(slot .capacity).present⟩⟩,
    slot .plan,slot .data,slot .count,slot .capacity⟩

end Theseus.Library.Mini.Growth
