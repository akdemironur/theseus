import BindingRead
import ReceiptProfiles
import ReuseReset
import Theseus.Framework.ProofRecall

/-! The keyed reads do not determine absolute slot numbers. Recover
    the selected operation from its binder view, the two retained
    subtrees and the enclosing syntax. Check all consumed positions. -/
noncomputable section
namespace OwnerReset.Replay.Bound
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework.Revalidate
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def request : BindingRead.Request := ⟨reset.key,4,[[0,0,1,0,0]]⟩
def expected : BindingRead.View := ⟨reset.fn.params,reset.signature,[binding]⟩
theorem before : BindingRead.read Pair.b request = some expected := rfl

def Outline (p : Program) (ss : List Stmt) : Prop :=
  ∃ c branch, p.funcs[4]?.map Func.body = some (.seq [.block (.branch c branch .skip :: ss)])

structure Current (a : Args) (p : Program) (ss : List Stmt) : Prop where
  same : BindingRead.read p request = BindingRead.read Pair.b request
  actual : (world a p).substitution = BindingRead.substitution p request
  leaves : plan.capture (world a p) = (prior a).inputs
  outline : Outline p ss
  record : p.records[0]? = some dropB.record
  constructAt : p.funcs[0]?.map Func.name = some adopt.key
  destroyAt : p.funcs[1]?.map Func.name = some dropB.call.key

variable {a : Args} {p : Program} {ss : List Stmt}

theorem Current.valid (h : Current a p ss) : Plan.Matches (world a p) (prior a) :=
  BindingRead.matches before h.same rfl h.actual rfl h.leaves

private theorem slot {key : String} {f : Func} {i : Nat}
    (rows : p.funcs.filter (·.name == key) = [f]) (pos : p.funcs[i]?.map Func.name = some key) :
    p.funcs[i]? = some f := by
  obtain ⟨x,atPos,name⟩ := Option.map_eq_some_iff.mp pos
  have member : x ∈ p.funcs.filter (·.name == key) :=
    List.mem_filter.mpr ⟨List.mem_of_getElem? atPos,by simp [name]⟩
  rw [rows] at member
  exact atPos.trans (congrArg some (List.mem_singleton.mp member))

theorem Current.cleanup (h : Current a p ss) : Binding.Holds p dropB.call := by
  have eq : Binding.read p dropB.call.key = dropB.call := congrArg Prod.fst h.leaves
  exact ⟨congrArg Binding.Read.functions eq,congrArg Binding.Read.constant eq⟩

theorem Current.position (h : Current a p ss) : p.funcs[1]? = some dropB.fn :=
  slot h.cleanup.rows h.destroyAt

/-- The outline leaves both retained operands open. Recover them from
    the separately compared sites at the same definition. -/
theorem Current.enclosing (h : Current a p ss) :
    p.funcs[4]? = some (Source.method ss) ∧
    p.funcs.filter (·.name == reset.key) = [Source.method ss] := by
  obtain ⟨d,key,atPos,rows,sig,params,_,_⟩ := BindingRead.sound (h.same.trans before)
  have name : d.fn.name = reset.key := d.name.trans key
  have result : d.fn.result = .void := congrArg Signature.result sig
  have barrier : d.fn.nonThrowing = true := congrArg Signature.nonThrowing sig
  change p.funcs[4]? = some d.fn at atPos
  obtain ⟨c,branch,outline⟩ := h.outline
  rw [atPos] at outline
  have body : d.fn.body = .seq [.block (.branch c branch .skip :: ss)] := Option.some.inj outline
  have guardSite : focus p reset.key 4 [0,0,0] =
      some ⟨reset.key,reset.fn.params,reset.signature,.expr Source.guard⟩ :=
    congrArg (fun x : plan.Inputs => x.2.2.2.1) h.leaves
  have branchSite : focus p reset.key 4 [0,0,1] =
      some ⟨reset.key,reset.fn.params,reset.signature,.stmt Source.branch⟩ :=
    congrArg (fun x : plan.Inputs => x.2.2.2.2.1) h.leaves
  obtain ⟨cond,_⟩ := focus_at .anonymous guardSite
  obtain ⟨arm,_⟩ := focus_at .anonymous branchSite
  have e₁ := cond.resolves
  have e₂ := arm.resolves
  rw [Option.some.inj (cond.selected.symm.trans atPos),body] at e₁
  rw [Option.some.inj (arm.selected.symm.trans atPos),body] at e₂
  have condEq : c = Source.guard := Occurrence.Node.expr.inj (Option.some.inj e₁)
  have armEq : branch = Source.branch := Occurrence.Node.stmt.inj (Option.some.inj e₂)
  rw [condEq,armEq] at body
  have fn : d.fn = Source.method ss := by
    calc d.fn = ⟨d.fn.name,d.fn.params,d.fn.result,d.fn.body,d.fn.nonThrowing⟩ := rfl
         _ = _ := by rw [name,params,result,body,barrier]; rfl
  exact ⟨atPos.trans (congrArg some fn),rows.trans (congrArg (fun x => [x]) fn)⟩

private theorem found {d : Definition p} {key : String} {f : Func}
    (named : d.key = key) (rows : p.funcs.filter (·.name == key) = [f]) : d.fn = f := by
  subst key
  have first := d.found
  rw [← List.head?_filter,rows] at first
  exact Option.some.inj first.symm

/-- User-facing source selection remains a separate current obligation.
    Body, positions and layout come from the new guard. -/
def Current.source (h : Current a p ss) (labels : Declarations p)
    (op maker : Definition p)
    (operation : select labels (.method "OwnerCell" "reset") (some "void (int *) noexcept") =
      .ok op)
    (construction : select labels (.constructor "OwnerCell") (some "void (int *) noexcept") =
      .ok maker)
    (opKey : op.key = reset.key) (makerKey : maker.key = adopt.key) : Source.Selected p ss := by
  have constructors : p.funcs.filter (·.name == adopt.key) = [adopt.fn] :=
    congrArg (fun x : plan.Inputs => x.2.2.1.functions) h.leaves
  have opBody := found opKey h.enclosing.2
  have makerBody := found makerKey constructors
  exact ⟨labels,op,maker,operation,construction,opKey,
    by rw [opBody]; exact h.enclosing.1,opBody,makerKey,
    by rw [makerBody]; exact slot constructors h.constructAt,makerBody,
    congrArg (fun x : plan.Inputs => x.2.1) h.leaves⟩

def suffix := Source.remaining Pair.Edits.newReset.fn

theorem current (a : Args) : Current a Pair.editB suffix :=
  ⟨rfl,rfl,rfl,⟨_,_,rfl⟩,rfl,rfl,rfl⟩

def selected (h : Current a Pair.editB suffix) : Source.Selected Pair.editB suffix :=
  h.source Pair.editB_declarations Pair.Edits.newReset ctor rfl rfl rfl rfl

def tape := cpp_receipt% "reset.json"

theorem exchanged (a : Args) (support : inputs a) :
    plan.readBack (plan.capture (world a Pair.editB)) tape.ordinals =
      some (plan.resolve (world a Pair.editB),[]) ∧
    Parent a Pair.editB 3 ∧
    plan.resolve (world a Pair.editB) = (prior a).answer := by
  have old : Plan.Checked law (world a Pair.b) (prior a) :=
    cpp_reopen% "reset.dag.json" a
  have now := current a
  have accepted : Plan.Accepted ReceiptCases.reset (prior a) tape := ⟨by decide,rfl,⟨rfl⟩⟩
  obtain ⟨ran,agrees,_,restored⟩ := old.exchange now.valid accepted support
  have after : Retained a (prior a).answer := restored
  refine ⟨ran,⟨after.apply (selected now) now.record now.position now.cleanup,?_⟩,agrees⟩
  intro j n target null γ i order stack vs k args ordinary room
  apply Replace.liftReplacement (y := some (j,n)) support target
  intro h
  refine (Replace.enter (selected now) h target null args ordinary (by omega)).trans ?_
  rw [Replace.revised (selected now) (Source.info "31:5" .void) "30:20" "31:12" "32:5" "32:11" rfl]
  refine (Replace.capture h "30:20" room _ _).trans ?_
  refine (Replace.dropSaved h "31:12" _ _ _).trans ?_
  exact (Replace.assign (u := Replace.localPtr (Unique.targetOf a.x)) h
    (by change "d5" ≠ "this"; decide) (by change "d5" ≠ "d3"; decide)
    "32:5" "32:11" _ _).trans Replace.newExit

/-- Move the destructor past the getter, keeping the same keyed reads,
    local declaration, operation index and replacement. -/
def swapped := {Pair.editB with funcs := match Pair.editB.funcs with
  | c :: d :: g :: rest => c :: g :: d :: rest
  | fs => fs}

theorem swappedRejected (a : Args) :
    Plan.Matches (world a swapped) (prior a) ∧
    BindingRead.read swapped request = BindingRead.read Pair.b request ∧
    Outline swapped suffix ∧ swapped.funcs[2]? = some dropB.fn ∧
    ¬ Current a swapped suffix := by
  refine ⟨⟨fixed _ _,rfl,rfl,rfl⟩,rfl,⟨_,_,rfl⟩,rfl,fun h => ?_⟩
  have mismatch : swapped.funcs[1]?.map Func.name ≠ some dropB.call.key := by decide
  exact mismatch h.destroyAt

/-- Both imports satisfy the retained trace. Swapping the enclosing
    statement lists would exchange the two- and three-slot siblings. -/
theorem crossedRejected (a : Args) :
    Current a Pair.b Source.rest ∧ Current a Pair.editB suffix ∧
    ¬ Current a Pair.editB Source.rest ∧ ¬ Current a Pair.b suffix := by
  refine ⟨⟨rfl,rfl,rfl,⟨_,_,rfl⟩,rfl,rfl,rfl⟩,current a,?_,?_⟩
  · intro stale
    have bad : some 3 = some 2 :=
      congrArg (Option.map fun f => (Source.remaining f).length) stale.enclosing.1
    contradiction
  · intro stale
    have bad : some 2 = some 3 :=
      congrArg (Option.map fun f => (Source.remaining f).length) stale.enclosing.1
    contradiction

#print axioms before
#print axioms Current.valid
#print axioms Current.cleanup
#print axioms Current.position
#print axioms Current.enclosing
#print axioms Current.source
#print axioms current
#print axioms selected
#print axioms exchanged
#print axioms swappedRejected
#print axioms crossedRejected

end OwnerReset.Replay.Bound
end
