import DirectB
import OwnerProvider
import tests.framework.KernelDeps

/-! Manually parameterize the single-field destructor once. Its code
    arguments are ordinary Lean data. Each program must independently
    realize the whole skeleton, keyed lookup and record layout. -/
noncomputable section
namespace GeneralB
open Theseus Theseus.Framework Theseus.Framework.Binding
open Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Owner.Move (cls site Support Ready Ids)
open DirectB (during after finished retained prior retired)
open Iris Iris.BI
local bi (IProp CppGF)

/-- Reuse the field-read syntax from the public owner example. The
    transfer parameter of Ids does not occur in this read. -/
def command (field : String) : Stmt :=
  .eval (.deleteObj (Ids.info "11:27" .void) false ((Ids.mk field "").read "11:34"))

structure Bound (p : Program) (d : Destructor) (field : String) (ri fi : Nat) : Prop where
  checked : d.In p ri fi
  owner : d.owner = cls
  layout : d.record = ⟨cls,[⟨field,.ptr .int,false⟩],some d.call.key,[],false,[]⟩
  runtime : d.call.constant = false
  notMain : d.call.key ≠ "main"
  result : d.fn.result = .void
  barrier : d.fn.nonThrowing = true
  body : d.fn.body = .seq [.block [command field]]

variable {p : Program} {d : Destructor} {f : String} {ri fi : Nat}
  {m : Memory} {s : Unique.Site} {q : Unique.Point} {k : Code} {vs : Stack}

theorem Bound.lookup (b : Bound p d f ri fi) :
    p.funcs.find? (·.name == d.call.key) =
      some ⟨d.call.key,[⟨"this",.ptr (.record cls),false⟩],.void,.seq [.block [command f]],true⟩ := by
  have hit := b.checked.voidCall b.result b.barrier
  rw [b.owner,b.body] at hit
  exact hit

abbrev inside (s : Unique.Site) (m : Memory) := Method.body cls s.loc .none m

theorem delete (ready : Ready f m s q) :
    Exec p (command f) (inside s (during f m s))
      (inside s (Unique.dispose (during f m s) q)) := by
  let mid := during f m s
  have active : Method.Direct mid s.loc ((site f s).header .destroying) cls :=
    ready.direct.destroying
  have slot : Slot mid s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    ready.slot.transport (by simp [mid,OneField.ending,OneField.replace,site,
      Unique.Site.field,Nat.ne_of_lt ready.support.before]) ready.slot.runtime
  have read : (inside s mid).member (.loc s.loc) f = .ok (.loc s.field) :=
    active.inside.member (f := ⟨f,false,some s.field,0⟩)
      (by simp [site,OneField.Site.header]; rfl) rfl
  have target : Unique.Target (inside s mid) q :=
    (retained ready.support).transport (fun _ _ lt => Method.prior lt)
  have commute : Unique.dispose (inside s mid) q = inside s (Unique.dispose mid q) := by
    cases q with
    | none => rfl
    | some j =>
      let ext := (Extension.call cls s.loc .none).thenDo .scope
      exact ext.commute _ j none (Unique.Target.bound (retained ready.support))
  rw [← commute]
  exact Exec.discard (target.delete (eval_read (Eval.member (active.self trivial) read)
    (Method.slot slot) (Unique.ptr_readable q)))

theorem execute (b : Bound p d f ri fi) (ready : Ready f m s q)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy d.call.key (.loc s.loc) :: k) vs m)
      (.live k vs (finished f m s q)) [.entered ⟨s.loc,0,d.call.key⟩] := by
  let c := site f s
  have enter := OneField.enter (s := c) (body := .seq [.block [command f]]) (k := k) (vs := vs)
    b.lookup d.nonemptyKey ready.support.nz ready.support.header ready.slot.runtime room
  have root : (after f m s q).blocks[s.root]? = some (some (c.header .destroying)) :=
    (prior ready.support (.inl rfl)).trans ready.direct.destroying.present
  have field : (after f m s q).blocks[s.member]? = some (some (s.image q)) := by
    rw [prior ready.support (.inr rfl)]
    simp only [during,OneField.ending,OneField.replace,site,
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt ready.support.before)]
    exact ready.slot.present
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ((delete ready _ _).trans ?_)))
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: OneField.tail c k) (.unit :: vs)
    (Method.frame cls s.loc .none (Unique.dispose (during f m s) q))) ?_ rfl ?_
  · change [fallthrough d.call.key .void (.barrier :: OneField.tail c k) vs
      (Method.frame cls s.loc .none (Unique.dispose (during f m s) q))] = _
    simp [fallthrough,b.notMain]
    rfl
  refine Method.leave.trans (To.step rfl rfl (To.step rfl rfl ?_))
  exact (OneField.teardown (s := c) (t := .ptr .int) (v := Unique.ptr q)
    ready.support.before root field rfl).trans (Segment.one rfl rfl)

/-- A direct coverage proof avoids even the use of a combined class
    declaration as a reducible name in the original instance. -/
theorem covers (h : Support f m s q) :
    Covers m (OwnerDestroy.record s q) s.ownsBlock := by
  intro key e valid own
  simp only [OwnerDestroy.record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases own with root|member
  · exact .inl (valid.record (name := cls) root h.header rfl)
  · obtain ⟨_,present⟩ := h.member
    exact .inr (valid.single member present rfl)

theorem provider (b : Bound p d f ri fi) :
    Owner.Destroy p d.call.key (Owner.Move.view f) := by
  intro γ m s x k vs sup room
  change Support f m s (Unique.targetOf x) at sup
  dsimp only [Owner.Move.view]
  apply Rule.inspect (sup.read (x := x))
  intro ready
  have gone := retired ready
  refine Rule.lift (out := finished f m s (Unique.targetOf x)) (exit := .fall)
    (execute b ready room) ?_
  have cover := (covers sup).append (Unique.payload.covers (h := x) sup.target)
  have exchange := heap.exchange (γ := γ) (ys := []) cover (by simp) (by simp) (by simp)
    gone.other gone.runtime
  unfold OwnerDestroy.resources
  iintro H
  imod exchange $$ H with ⟨W,-⟩
  imodintro
  iframe W
  ipureintro
  exact ⟨rfl,rfl,gone⟩

theorem original : Bound Pair.b OwnerDestroy.dropB Owner.Move.localIds.field 0 1 :=
  ⟨OwnerDestroy.validB,rfl,rfl,rfl,by decide,rfl,rfl,rfl⟩

theorem source : Owner.Destroy Pair.b OwnerDestroy.dropB.call.key Owner.Provider.concrete :=
  provider original

theorem relocated (binding : DirectB.shifted.In Pair.clientAB 3 15) :
    Bound Pair.clientAB DirectB.shifted DirectB.mapped.field.id 3 15 :=
  ⟨binding,rfl,rfl,rfl,by decide,rfl,rfl,rfl⟩

theorem applyTarget (binding : DirectB.shifted.In Pair.clientAB 3 15) :
    Owner.Destroy Pair.clientAB DirectB.shifted.call.key (Owner.Move.view DirectB.mapped.field.id) :=
  provider (relocated binding)

theorem target :
    Owner.Destroy Pair.clientAB DirectB.shifted.call.key (Owner.Move.view DirectB.mapped.field.id) :=
  applyTarget DirectB.binding

theorem rejectOriginalField :
    ¬ Bound Pair.clientAB DirectB.shifted Owner.Move.localIds.field 3 15 := by
  intro stale
  have same := congrArg (fun r => r.fields.head?.map Param.id) stale.layout
  exact (by decide : some DirectB.mapped.field.id ≠ some Owner.Move.localIds.field) same

theorem rejectOriginalPosition :
    ¬ Bound Pair.clientAB DirectB.shifted DirectB.mapped.field.id 0 1 := by
  intro stale
  have same := congrArg (Option.map Record.name) stale.checked.recordAt
  exact (by decide : Pair.clientAB.records[0]?.map Record.name ≠ some DirectB.shifted.record.name) same

#print axioms Bound.lookup
#print axioms delete
#print axioms execute
#print axioms covers
#print axioms provider
#print axioms original
#print axioms source
#print axioms relocated
#print axioms applyTarget
#print axioms target
#print axioms rejectOriginalField
#print axioms rejectOriginalPosition

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← Lean.getEnv
  let block := [`Combined,`LinkedShift,`Transported,`TransportSource,`TransportWitness,
    `DestroyRegion,`Owner.Native,`Owner.Install,``Transport.method,``Transport.segment,
    ``DirectB.prepare,``DirectB.destroy,``DirectB.directAB,``DirectB.realize,``DirectB.dispose,
    ``DirectB.path,``Owner.Provider.destroy,``Owner.Provider.destroyIn,``OwnerDestroy.destroy,
    ``OwnerDestroy.destroyRule,``OwnerDestroy.Ready.invoke,``OwnerDestroy.Ready.runBody]
  let common := [``provider,``execute,``Bound.lookup,``delete,``DirectB.retired,``OneField.enter,
    ``OneField.teardown,``Unique.Target.delete,``Owner.Move.Support.read,``heap.exchange]
  Tests.checkPass env [``source] (block ++ [`ShiftTest,``DirectB.shifted,``DirectB.mapped,
    ``Pair.ab,``Pair.ba,``Pair.clientAB,`Pair.clientBA,``target])
    (common ++ [``original,``OwnerDestroy.validB,``Pair.b])
  Tests.checkPass env [``target] (block ++ [``source,``original,``OwnerDestroy.validB])
    (common ++ [``applyTarget,``relocated,``DirectB.binding,``Pair.clientAB])

end GeneralB
