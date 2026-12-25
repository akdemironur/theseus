import Theseus.Framework.Binding
import Theseus.Library.DirectDestroy

/-! Transport for local code ending in fall-through or a returned value.
    Instantiate the source proof with the empty suffix. The target continuation
    is a parameter and is never renamed. Only the callee's instructions and
    field IDs in blocks of its declaring type can change. The caller supplies
    the instruction action of the checked declaration map and proves finite
    machine comparisons on a source-closed region. -/
noncomputable section
namespace Theseus.Framework.Transport
open Logic Logic.Indexed RollbackTrace Iris Iris.BI
open CoreLife (outgoing mem_outgoing)
local bi (IProp CppGF)

/-- Field IDs are local to the declaring type. The instruction action is
    restricted below by the actual successors and observations of every
    active instruction, including dispatch with the target suffix. -/
structure Action where
  owner : String
  field : String → String
  injective : Function.Injective field
  instruction : Instr → Instr

namespace Action

def block (a : Action) (b : Block) : Block :=
  { b with fields := if b.ty = some (.record a.owner) then
      b.fields.map fun f => {f with id := a.field f.id}
    else b.fields }

def memory (a : Action) (m : Memory) : Memory :=
  { m with blocks := m.blocks.map (Option.map a.block) }

def state (a : Action) (k : Code) : State → State
  | .live code vs m => .live (code.map a.instruction ++ k) vs (a.memory m)
  | .final o => .final o

variable {a : Action} {m : Memory} {b : Block} {j : Nat}

theorem outside (different : b.ty ≠ some (.record a.owner)) : a.block b = b := by
  simp [block,different]

theorem size (a : Action) (m : Memory) : (a.memory m).blocks.size = m.blocks.size := by
  simp [memory]

theorem present (h : m.blocks[j]? = some (some b)) :
    (a.memory m).blocks[j]? = some (some (a.block b)) := by
  simp [memory,Array.getElem?_map,h]

theorem origin (h : (a.memory m).blocks[j]? = some (some b)) :
    ∃ c, m.blocks[j]? = some (some c) ∧ a.block c = b := by
  simp only [memory,Array.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨_,found,c,rfl,rfl⟩ := h
  exact ⟨c,found,rfl⟩

/-- Indexed cells and allocation tickets retain keys, types, identities,
    aliases, generations and phases in both directions. -/
theorem valid (a : Action) (m : Memory) (key : Key) (e : Entry) :
    Valid (a.memory m) key e ↔ Valid m key e := by
  constructor
  · intro v
    cases v with
    | element h =>
      obtain ⟨b,found,rfl⟩ := origin h.present
      exact .element ⟨h.nz,found,h.bound,h.ty,h.gen,h.state,h.stored,h.shape,h.runtime⟩
    | allocation h =>
      obtain ⟨b,found,rfl⟩ := origin h.present
      exact .allocation ⟨h.nz,found,h.storage,h.ty,h.extent⟩
  · intro v
    cases v with
    | element h =>
      exact .element ⟨h.nz,present h.present,h.bound,h.ty,h.gen,h.state,h.stored,h.shape,h.runtime⟩
    | allocation h => exact .allocation ⟨h.nz,present h.present,h.storage,h.ty,h.extent⟩

theorem heap_eq (a : Action) (γ : GName) (m : Memory) : heap γ (a.memory m) = heap γ m :=
  congrArg (inventory γ) (funext fun key => funext fun e => propext (a.valid m key e))

variable {addr dest : Addr} {id : String} {f : Theseus.Member}

theorem direct (a : Action) (h : Library.Method.Direct m addr b a.owner) :
    Library.Method.Direct (a.memory m) addr (a.block b) a.owner :=
  ⟨h.nz,present h.present,h.bound,h.ty,h.active,h.elems,h.derived,h.site,h.runtime⟩

/-- Preserve the selected member and the absence of an earlier match.
    Equating spelling alone would allow capture under a noninjective map. -/
private theorem find (a : Action) (ty : b.ty = some (.record a.owner)) (id : String) :
    (a.block b).fields.find? (·.id == a.field id) =
      (b.fields.find? (·.id == id)).map (fun f => {f with id := a.field f.id}) := by
  have same (f : Theseus.Member) : (a.field f.id == a.field id) = (f.id == id) := by
    apply Bool.eq_iff_iff.mpr
    simp [a.injective.eq_iff]
  simp [block,ty,List.find?_map,Function.comp_def,same]

theorem member (a : Action) (h : Library.Method.Direct m addr b a.owner)
    (found : b.fields.find? (·.id == id) = some f) (bound : f.binding = some dest) :
    (a.memory m).member (.loc addr) (a.field id) = .ok (.loc dest) := by
  apply (a.direct h).member (f := {f with id := a.field f.id}) _ bound
  rw [a.find h.ty,found]
  rfl

theorem frame (a : Action) (addr : Addr) (m : Memory) :
    a.memory (Library.Method.frame a.owner addr .none m) =
      Library.Method.frame a.owner addr .none (a.memory m) := by
  simp [memory,Library.Method.frame,Library.Method.Arg.attach]
  rfl

private theorem during (a : Action) (addr : Addr) (m : Memory) (b : Block) :
    a.memory (Library.Method.Direct.during m addr b) =
      Library.Method.Direct.during (a.memory m) addr (a.block b) := by
  simp [memory,Library.Method.Direct.during,Library.OneField.replace]
  rfl

def layout (a : Action) (r : Record) : Record :=
  {r with fields := r.fields.map fun f => {f with id := a.field f.id}}

end Action

variable {p q : Program} {a : Action} {k code : Code} {vs stack : Stack}
  {m out : Memory} {s t : State} {word : Word}

/-- Check the entire native successor list, including multiplicity and
    order, independently of the source proof and its postcondition. -/
structure Edge (a : Action) (k : Code) (p q : Program) (s : State) : Prop where
  choices : outgoing q (a.state k s) = (outgoing p s).map (a.state k)
  events : ∀ t ∈ outgoing p s, observe (a.state k s) (a.state k t) = observe s t

theorem Edge.steps (h : Edge a k p q s) :
    Step q .all (a.state k s) t ↔
      ∃ u, Step p .all s u ∧ a.state k u = t := by
  simp only [← mem_outgoing,h.choices,List.mem_map]

theorem Edge.progress (h : Edge a k p q (.live code vs m)) :
    ∃ t, Step q .all (a.state k (.live code vs m)) t := by
  obtain ⟨u,move⟩ := live_progress p code vs m
  exact ⟨_,h.steps.mpr ⟨u,move,rfl⟩⟩

/-- For an ordinary target call suffix, dispatch sees the same receiver as
    it does with the empty suffix. Other suffixes need their own edge check. -/
theorem ordinary (ok : Object.Ordinary k) (m : Memory) (obj : Value) :
    dispatchPhase m obj k = dispatchPhase m obj [] := ok m obj

/-- The source region may be described by an invariant or a finite table.
    Its obligations end before the caller runs. -/
def Closed (p : Program) (region : State → Prop) : Prop :=
  ∀ i code vs m, region (.live (i :: code) vs m) →
    ∀ t ∈ outgoing p (.live (i :: code) vs m), region t

def Embeds (a : Action) (k : Code) (p q : Program) (region : State → Prop) : Prop :=
  ∀ i code vs m, region (.live (i :: code) vs m) → Edge a k p q (.live (i :: code) vs m)

variable {region : State → Prop}

/-- Induct on the unchanged proof, matching every target choice to the
    corresponding source choice. A source step at the cut would finish
    the machine, so it cannot be part of a segment with a live endpoint. -/
theorem segment (source : Segment p s (.live [] vs out) word)
    (entry : region s) (closed : Closed p region) (binding : Embeds a k p q region) :
    Segment q (a.state k s) (.live k vs (a.memory out)) word := by
  generalize stop : State.live [] vs out = endState at source
  induction source with
  | refl => rw [← stop]; exact .refl
  | @next front values store w target v obs tail ih =>
    cases front with
    | nil =>
      have impossible := tail _ .finish
      subst target
      unfold finish at impossible
      split at impossible <;> cases impossible
    | cons i rest =>
      have edge := binding i rest values store entry
      refine Segment.next (w := w) (v := v) ?_ ?_
      · intro u step
        obtain ⟨u,move,rfl⟩ := edge.steps.mp step
        exact (edge.events u (mem_outgoing.mpr move)).trans (obs u move)
      · intro u step
        obtain ⟨u,move,rfl⟩ := edge.steps.mp step
        exact ih u move (closed _ _ _ _ entry u (mem_outgoing.mpr move)) stop

/-- Exits admitted by this cut. Propagation and jumps inspect the suffix
    and require different closure proofs. -/
inductive Returns : Exit → Prop where
  | fall : Returns .fall
  | value (v : Value) : Returns (.value v)

variable {γ : GName} {exit : Exit} {P R : Assertion} {cost : Nat}

/-- The source judgment carries its endpoint update separately from the
    all-choice execution. Assertions here name fixed ownership resources.
    Changes to a public representation require a separate adapter. -/
structure Local (γ : GName) (p : Program) (code : Code) (stack : Stack) (m : Memory)
    (P : Assertion) (vs : Stack) (exit : Exit) (out : Memory) (word : Word)
    (R : Assertion) (cost : Nat) : Prop where
  returns : Returns exit
  path : Segment p (.live code stack m) (resume [] vs exit out) word
  resources : heap γ m ∗ P ⊢ |==> (heap γ out ∗ R)
  charge : out.blocks.size = m.blocks.size + cost

def exactPost (m : Memory) (exit : Exit) (out : Memory) (word : Word)
    (R : Assertion) (cost : Nat) : Ensures := fun e actual w =>
  iprop(⌜e = exit ∧ actual = out ∧ w = word ∧ actual.blocks.size = m.blocks.size + cost⌝ ∗ R)

/-- Reuse the source heap update under an arbitrary external frame. Rule.lift
    passes the exact extended history to the target continuation. -/
theorem rule (source : Local γ p code stack m P vs exit out word R cost)
    (entry : region (.live code stack m)) (closed : Closed p region)
    (binding : Embeds a k p q region) :
    Rule γ q (a.state k (.live code stack m)) (a.memory m) P k vs
      (exactPost (a.memory m) exit (a.memory out) word R cost) := by
  have path : Segment q (a.state k (.live code stack m))
      (resume k vs exit (a.memory out)) word := by
    cases source.returns <;> exact segment source.path entry closed binding
  refine Rule.lift path ?_
  unfold exactPost
  rw [a.heap_eq,a.heap_eq]
  iintro H
  imod source.resources $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,by rw [a.size,a.size,source.charge]⟩

/-- One declaration read for a direct, nonthrowing nullary member.
    Its target body and shifted field table are checked against the actual
    target program. Further reachable instructions still need Embeds. -/
structure Method where
  call : Binding.Read
  result : Ty
  (body mapped : Stmt)
  layout : Record

def Method.fn (d : Method) (a : Action) (body : Stmt) : Func :=
  ⟨d.call.key,[⟨"this",.ptr (.record a.owner),false⟩],d.result,body,true⟩

structure Realization (a : Action) (p q : Program) (d : Method) : Prop where
  source : Binding.Holds p d.call
  unique : d.call.functions = [d.fn a d.body]
  target : Binding.Holds q {d.call with functions := [d.fn a d.mapped]}
  original : p.records.filter (·.name == a.owner) = [d.layout]
  shifted : q.records.filter (·.name == a.owner) = [a.layout d.layout]
  body : a.instruction (.exec d.body) = .exec d.mapped
  endCall : a.instruction (.endCall d.call.key d.result) = .endCall d.call.key d.result
  barrier : a.instruction .barrier = .barrier

namespace Realization
variable {d : Method} {addr : Addr} {b : Block}

private theorem fromLookup (h : Realization a p q d) :
    p.funcs.find? (·.name == d.call.key) = some (d.fn a d.body) := by
  rw [h.source.first,h.unique]
  rfl

theorem toLookup (h : Realization a p q d) :
    q.funcs.find? (·.name == d.call.key) = some (d.fn a d.mapped) := h.target.first

/-- Derive the transition into the mapped body, including the exact
    receiver slot and noexcept barrier, for any ordinary caller suffix. -/
theorem invoke (h : Realization a p q d) (i : Info) (vs : Stack)
    (fixed : a.instruction (.invoke i d.call.key [0]) = .invoke i d.call.key [0])
    (plain : isVirtual d.call.key = false) (ordinary : Object.Ordinary k)
    (this : Library.Method.Direct m addr b a.owner) (live : b.phase = .live)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Edge a k p q (.live [.invoke i d.call.key [0]] (.ptr addr :: vs) m) := by
  have next := a.direct this
  have first := Library.Method.invoke_eq (arg := .none) (i := i) (vs := vs)
    (args := .ptr addr :: vs) (order := [0]) (k := []) plain h.fromLookup rfl this.runtime
    room trivial this.mostDerived (this.checkCall (.inl live)) this.recordName rfl
  have second := Library.Method.invoke_eq (arg := .none) (i := i) (vs := vs)
    (args := .ptr addr :: vs) (order := [0]) (k := k) plain h.toLookup (ordinary _ _)
    next.runtime (by rw [a.size]; exact room) trivial next.mostDerived
    (next.checkCall (.inl live)) next.recordName rfl
  constructor
  · simp only [Action.state,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      fixed,first,second,↓reduceIte,h.body,h.endCall,h.barrier,a.frame]
  · intro t _
    simp only [Action.state,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      fixed,observe]

/-- Expose a single native destructor successor and its exact entry event.
    Direct.destroy packages this step as a Segment. Here the finite list
    is needed before applying the transport induction. -/
theorem destroyStep {r : Binding.Read} {body : Stmt} {owner : String}
    (bound : Binding.Holds p r)
    (one : r.functions = [⟨r.key,[⟨"this",.ptr (.record owner),false⟩],.void,body,true⟩])
    (this : Library.Method.Direct m addr b owner) (live : b.phase = .live)
    (zero : addr.index = 0) (owed : b.owedAt = none) (named : r.key.isEmpty = false)
    (room : m.blocks.size + 1 ≤ 2^31) (vs : Stack) (k : Code) :
    let s := State.live (.destroy r.key (.loc addr) :: k) vs m
    let t := State.live (.exec body :: .endCall r.key .void :: .barrier ::
        Library.Method.Direct.cleanup addr k)
      vs (Library.Method.frame owner addr .none (Library.Method.Direct.during m addr b))
    outgoing p s = [t] ∧ observe s t = [.entered ⟨addr,b.generation,r.key⟩] := by
  dsimp only
  have phase : m.beginDestruction (.loc addr) = .ok (Library.Method.Direct.during m addr b) := by
    simp only [Memory.beginDestruction,Memory.storageAt,this.nz,this.present,zero,live,
      Bind.bind,Except.bind,↓reduceIte]
    rfl
  have owedAt : missingReplacement m (.loc addr) = none := by
    simp [missingReplacement,this.present,owed]
  have enter := Library.Method.enterFunction_eq (arg := .none) (a := addr)
    (cls := owner) (fn := r.key) (code := body) (result := .void) (barrier := true)
    (setup := []) (k := Library.Method.Direct.cleanup addr k) (vs := vs)
    (bound.first.trans (by rw [one]; rfl)) this.destroying.runtime
    (by simpa [Library.Method.Direct.during,Library.OneField.replace,
      Library.Method.Arg.cost] using room) trivial this.destroying.recordName
  constructor
  · change [autoDestroy p r.key (.loc addr) k vs m] = _
    simp only [autoDestroy,owedAt,destroyObject,named,Bool.false_eq_true,↓reduceIte,phase,
      bound.barrier,one,List.any_cons,this.destroying.address,Bind.bind,Except.bind]
    change [(match enterFunction p r.key (.ptr addr :: Library.Method.Arg.none.values)
      (Library.Method.Direct.cleanup addr k) vs (Library.Method.Direct.during m addr b) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have seen := (this.destroying.inside (arg := .none)).present
    change (Library.Method.frame owner addr .none
      (Library.Method.Direct.during m addr b)).blocks[addr.block]? = _ at seen
    simp only [observe,this.present,seen,named,live]
    rfl

theorem destroy (h : Realization a p q d) (k : Code) (vs : Stack)
    (fixed : a.instruction (.destroy d.call.key (.loc addr)) = .destroy d.call.key (.loc addr))
    (drop : a.instruction .drop = .drop)
    (members : a.instruction (.destroyMembers (.loc addr)) = .destroyMembers (.loc addr))
    (result : d.result = .void) (named : d.call.key.isEmpty = false)
    (this : Library.Method.Direct m addr b a.owner) (live : b.phase = .live)
    (zero : addr.index = 0) (owed : b.owedAt = none) (room : m.blocks.size + 1 ≤ 2^31) :
    Edge a k p q (.live [.destroy d.call.key (.loc addr)] vs m) := by
  have first := destroyStep (body := d.body) h.source (by rw [h.unique]; simp [Method.fn,result])
    this live zero owed named room vs []
  have second := destroyStep (body := d.mapped) h.target (by simp [Method.fn,result]) (a.direct this)
    live zero owed named (by rw [a.size]; exact room) vs k
  have last := h.endCall
  rw [result] at last
  dsimp only at first second
  constructor
  · simp only [Action.state,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      fixed,first.1,second.1,Library.Method.Direct.cleanup,h.body,last,h.barrier,
      drop,members,a.frame,a.during]
  · intro u step
    rw [first.1] at step
    obtain rfl := List.mem_singleton.mp step
    rw [first.2]
    simp only [Action.state,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      fixed,Library.Method.Direct.cleanup,h.body,last,h.barrier,drop,members,a.frame,a.during]
    exact second.2

end Realization

/-- The local cut starts at the dispatch instruction, after the caller has
    prepared the receiver. The destructor requires its actual registration
    and preserves both the member cleanup and its place in the suffix. -/
inductive Entry (a : Action) (d : Method) (k : Code) (addr : Addr) (b : Block) :
    Instr → Stack → Prop where
  | invoke (i : Info) (vs : Stack) (plain : isVirtual d.call.key = false)
      (ordinary : Object.Ordinary k) :
      Entry a d k addr b (.invoke i d.call.key [0]) (.ptr addr :: vs)
  | destroy (vs : Stack) (registration : d.layout.dtor = some d.call.key)
      (result : d.result = .void) (named : d.call.key.isEmpty = false)
      (zero : addr.index = 0) (owed : b.owedAt = none)
      (drop : a.instruction .drop = .drop)
      (members : a.instruction (.destroyMembers (.loc addr)) = .destroyMembers (.loc addr)) :
      Entry a d k addr b (.destroy d.call.key (.loc addr)) vs

/-- The common proof for both entry modes. The binding proof discharges
    dispatch. The remaining obligations concern the source successor(s)
    and mapped body instructions only. The body region need not contain
    the call itself or any target continuation state. -/
theorem method {d : Method} {addr : Addr} {b : Block} {op : Instr}
    (source : Local γ p [op] stack m P vs exit out word R cost)
    (binding : Realization a p q d) (launch : Entry a d k addr b op stack)
    (fixed : a.instruction op = op) (this : Library.Method.Direct m addr b a.owner)
    (live : b.phase = .live) (room : m.blocks.size + 1 ≤ 2^31)
    (enters : ∀ t ∈ outgoing p (.live [op] stack m), region t)
    (closed : Closed p region) (body : Embeds a k p q region) :
    Rule γ q (.live (op :: k) stack (a.memory m)) (a.memory m) P k vs
      (exactPost (a.memory m) exit (a.memory out) word R cost) := by
  have first : Edge a k p q (.live [op] stack m) := by
    cases launch with
    | invoke i args plain ordinary => exact binding.invoke i args fixed plain ordinary this live room
    | destroy args _ result named zero owed drop members =>
      exact binding.destroy k stack fixed drop members result named this live zero owed room
  let all := fun s => s = State.live [op] stack m ∨ region s
  have next : Closed p all := by
    rintro i code xs mem (entry|inside) t step
    · rw [entry] at step
      exact .inr (enters t step)
    · exact .inr (closed _ _ _ _ inside t step)
  have aligned : Embeds a k p q all := by
    rintro i code xs mem (entry|inside)
    · rw [entry]
      exact first
    · exact body _ _ _ _ inside
  simpa only [Action.state,List.map_cons,List.map_nil,List.cons_append,List.nil_append,fixed]
    using rule source (region := all) (.inl rfl) next aligned

end Theseus.Framework.Transport
