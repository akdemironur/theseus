import Theseus.Library.Mini.Reserve
import Theseus.Library.Initializer

/-! Initializing a member consumes exactly its reserved destination.
The source is a by-reference argument and survives the private frame. -/
namespace Theseus.Library.Mini.Fresh
open Logic Logic.Indexed

variable {f : Fresh} {q : State} {id name : String} {a : Addr} {p : Program} {r : Plan}

abbrev frame (f : Fresh) (id name : String) (a : Addr) (q : State) (k : Nat) :=
  Method.frame cls f.site.loc (.record id name a) (f.stage q k)

private theorem receiver (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (distinct : id ≠ "this") (k : Nat) :
    fieldOwner (f.frame id name a q k) none = .ok (.loc f.site.loc) := by
  let m := f.frame id name a q k
  let d : Addr := ⟨(f.stage q k).blocks.size,0⟩
  have lookup : m.lookup "this" = .ok (.loc d) := by
    simp [m,Method.frame,Method.scope,Method.Arg.names,Memory.lookup,List.lookup,
      beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
    rfl
  have present : m.blocks[d.block]? = some (some (Method.self cls f.site.loc)) := by
    simp [m,Method.frame,Method.Arg.attach,d]
  have load : m.load (.loc d) = .ok (.ptr f.site.loc) := by
    have pos : d.block ≠ 0 := by simp [d,size]
    simp only [Memory.load,Memory.element,Memory.storageAt,pos,present,↓reduceIte]
    rfl
  have root : m.element f.site.loc = .ok (f.site.header .constructing) :=
    ((f.root q k nz rt).inside (arg := .record id name a)).element
  change fieldOwner m none = _
  simp only [fieldOwner,lookup,load,Memory.deref,root,Bind.bind,Except.bind]
  rfl

private theorem pending (u : Column) :
    (f.frame id name a q (u.number-1)).element (u.addr f.site) = .ok (u.pending f.site) := by
  have pres : (f.frame id name a q (u.number-1)).blocks[(u.addr f.site).block]? =
      some (some (u.pending f.site)) := by
    cases u <;> simp only [frame,Method.frame,Method.Arg.attach,stage,objects,Column.addr,Column.number,
      site,Array.getElem?_push,Array.size_push]
    all_goals repeat' first | rfl | omega | split
  simp only [Memory.element,Memory.storageAt,pres,u.nz,↓reduceIte]
  rfl

private theorem install (u : Column) :
    (f.frame id name a q (u.number-1)).initScalar (u.addr f.site) (u.value q) =
      .ok (f.frame id name a q u.number) := by
  simp only [Memory.initScalar,pending,Bind.bind,Except.bind,Pure.pure,Except.pure]
  have ok : (u.addr f.site).index = 0 ∧ (u.pending f.site).size = 1 ∧
      (u.pending f.site).phase = .reserved ∧ (u.pending f.site).scalarPrefix = none :=
    ⟨rfl,rfl,rfl,rfl⟩
  rw [ite_eq_left ok]
  cases u <;> simp (disch := omega) [frame,Method.frame,Method.Arg.attach,stage,objects,
    Column.addr,Column.number,site,Array.setIfInBounds,Array.set_push,Nat.add_assoc] <;> rfl

theorem write (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (u : Column) :
    (f.frame id name a q (u.number-1)).initField (.loc f.site.loc) u.field (u.value q) =
      .ok (f.frame id name a q u.number) := by
  have elem : (f.frame id name a q (u.number-1)).element f.site.loc =
      .ok (f.site.header .constructing) :=
    ((f.root q _ nz rt).inside (arg := .record id name a)).element
  have select : (f.frame id name a q (u.number-1)).member (.loc f.site.loc) u.field.id =
      .ok (.loc (u.addr f.site)) := by
    simp only [Memory.member,Memory.recordAt,elem,Bind.bind,Except.bind]
    cases u <;> rfl
  have commit := install (id := id) (name := name) (a := a) (f := f) (q := q) u
  cases u <;> simp only [Memory.initField,select,commit,Bind.bind,Except.bind] <;> rfl

abbrev emptyFrame (f : Fresh) (r : Plan) := f.frame "d22" planCls r.loc (State.empty r)

theorem empty_body (h : PlanLayout f.before r) :
    Exec p Source.ctor.body (f.emptyFrame r 0) (f.emptyFrame r 4) := by
  have small : r.loc.block < f.bs.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  have nz : f.bs.size ≠ 0 := by omega
  have rt := h.direct.runtime
  have name : (f.emptyFrame r 0).lookup "d22" = .ok (.loc r.loc) := rfl
  have present := (f.prior_plan (State.empty r) h 0).direct
  have prior : (f.emptyFrame r 0).address (.loc r.loc) = .ok (.ptr r.loc) := by
    have same : (f.emptyFrame r 0).blocks[r.root]? = (f.stage (State.empty r) 0).blocks[r.root]? :=
      Method.prior (cls := cls) (a := f.site.loc) (arg := .record "d22" planCls r.loc)
        (m := f.stage (State.empty r) 0) (by rw [size]; exact Nat.lt_of_lt_of_le small (by omega))
    exact (present.transport same rt).address
  have distinct : "d22" ≠ "this" := by decide
  have plan : Exec p (.fieldInit Source.plan
      (Source.addr "78:54" planTy (Source.variableAt "78:55" "d22" planTy)))
      (f.emptyFrame r 0) (f.emptyFrame r 1) :=
    Initializer.scalar (Object.addressOf (Eval.var name) prior) rfl (fun _ _ => rfl)
      (receiver nz rt distinct 0) (write nz rt .plan)
  have data : Exec p (.fieldInit Source.data (Source.null "78:64" tableTy))
      (f.emptyFrame r 1) (f.emptyFrame r 2) :=
    Initializer.scalar (Eval.cast Eval.lit (by decide) rfl) rfl (fun _ _ => rfl)
      (receiver nz rt distinct 1) (write nz rt .data)
  have count : Exec p (.fieldInit Source.count (.lit (Source.info "78:76") 0))
      (f.emptyFrame r 2) (f.emptyFrame r 3) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (receiver nz rt distinct 2) (write nz rt .count)
  have capacity : Exec p (.fieldInit Source.capacity (.lit (Source.info "78:84") 0))
      (f.emptyFrame r 3) (f.emptyFrame r 4) :=
    Initializer.scalar Eval.lit rfl (fun _ _ => rfl) (receiver nz rt distinct 3) (write nz rt .capacity)
  intro k vs
  exact Arguments.seq.trans ((plan _ _).trans ((data _ _).trans ((count _ _).trans
    ((capacity _ _).trans (Arguments.block.trans (To.leave rfl))))))

end Theseus.Library.Mini.Fresh
