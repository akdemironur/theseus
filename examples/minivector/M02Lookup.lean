import M01Representation

namespace Theseus.Library.Mini.Source

def info (pos : String) (t := Ty.int) (c := Cat.prvalue) : Info :=
  ⟨t,c,"mini_vector.hpp:" ++ pos⟩
def variableAt (pos id : String) (t : Ty) := Expr.var (info pos t .lvalue) id
def read (pos : String) (t : Ty) (e : Expr) := Expr.cast (info pos t) "LValueToRValue" e
def readVar (pos id : String) (t := Ty.int) := read pos t (variableAt pos id t)
def addr (pos : String) (t : Ty) (e : Expr) := Expr.unary (info pos (.ptr t)) "&" false e
def deref (pos : String) (t : Ty) (e : Expr) := Expr.unary (info pos t .lvalue) "*" false e
def self (pos : String) (t := ty) := deref pos t (readVar pos "this" (.ptr t))
def field (pos : String) (f : Param) (t := ty) :=
  Expr.member (info pos f.ty .lvalue) (self pos t) f.id
def load (pos : String) (f : Param) (t := ty) := read pos f.ty (field pos f t)
def null (pos : String) (t : Ty) :=
  Expr.cast (info pos t) "NullToPointer" (.lit (info pos (.ptr .void)) 0)

def receiver (t := ty) : Param := ⟨"this",.ptr t,false⟩
def allocations : Param := ⟨"field:GrowthPlan/allocations",.int,false⟩
def copies : Param := ⟨"field:GrowthPlan/copies",.int,false⟩
def destroyed : Param := ⟨"field:GrowthPlan/destroyed",.int,false⟩
def planRecord : Record := {name := planCls, fields := [allocations,copies,destroyed]}
def value : Param := ⟨"field:Tracked/value",.int,false⟩
def itemPlan : Param := ⟨"field:Tracked/plan",.ptr planTy,false⟩
def trackedRecord : Record :=
  {name := trackedCls, fields := [value,itemPlan], dtor := some trackedDtorName}
def plan : Param := ⟨"field:MiniVector/plan",.ptr planTy,false⟩
def data : Param := ⟨"field:MiniVector/data",tableTy,false⟩
def count : Param := ⟨"field:MiniVector/n",.int,false⟩
def capacity : Param := ⟨"field:MiniVector/cap",.int,false⟩
def record : Record := {name := cls, fields := [plan,data,count,capacity], dtor := some dtorName}

def checkAllocation (pos : String) :=
  Stmt.eval (.call (info pos .void) allocationName [addr pos planTy (deref pos planTy (load pos plan))])
def newSlots := Expr.newObj (info "54:12" tableTy) (some (readVar "54:25" "d6"))
  (some (.initList (info "54:27" (.array ptrTy 0)) []))
def tableBody := [
  checkAllocation "53:5",
  Stmt.eval (.binary (info "54:5" tableTy .lvalue) "=" (field "54:5" data) newSlots)]
def tableCtor : Func := ⟨tableCtorName,[receiver ty,⟨"d5",planTy,true⟩,⟨"d6",.int,false⟩],
  .void,.seq [
    .fieldInit plan (addr "52:43" planTy (variableAt "52:44" "d5" planTy)),
    .fieldInit data (null "52:53" tableTy),.fieldInit count (.lit (info "52:65") 0),
    .fieldInit capacity (readVar "52:73" "d6"),.block tableBody],false⟩

def entry (pos : String) (idx : Expr) :=
  Expr.binary (info pos ptrTy .lvalue) "[]" (load pos data) idx
def element (pos index : String) (idx : Expr) := deref pos trackedTy (read index ptrTy (entry index idx))
def atResult := Expr.cast (info "106:52" trackedTy .lvalue) "NoOp"
  (element "106:52" "106:53" (readVar "106:58" "d16"))
def access : Func := ⟨atName,[receiver ty,⟨"d16",.int,false⟩],trackedTy,
  .seq [.block [.ret (some atResult)]],true⟩

def freeSlots (pos arg : String) := Expr.deleteObj (info pos .void) true (load arg data)
def destroyBody := [
  Stmt.eval (.call (info "159:5" .void) clearName [addr "159:5" ty (self "159:5")]),
  Stmt.eval (freeSlots "160:5" "160:14")]
def destroy : Func := ⟨dtorName,[receiver ty],.void,.seq [.block destroyBody],true⟩

variable {p : Program} (link : p = App.program)
include link

theorem plan_def : p.records.find? (·.name == planCls) = some planRecord := by subst p; rfl
theorem tracked_def : p.records.find? (·.name == trackedCls) = some trackedRecord := by subst p; rfl
theorem record_def : p.records.find? (·.name == cls) = some record := by subst p; rfl
theorem table_def : p.funcs.find? (·.name == tableCtorName) = some tableCtor := by subst p; rfl
theorem access_def : p.funcs.find? (·.name == atName) = some access := by subst p; rfl
theorem destroy_def : p.funcs.find? (·.name == dtorName) = some destroy := by subst p; rfl

end Theseus.Library.Mini.Source

namespace Theseus.Library.Mini.Source

def appendArg := variableAt "59:27" "d7" trackedTy
def appendRight := Tracked.make (info "59:15").atLoc (info "59:19").atLoc trackedCopyName [appendArg]
def appendLeft := entry "59:5" (load "59:10" count)
def appendWrite := Stmt.eval (.cleanup (info "59:5" ptrTy .lvalue)
  (.binary (info "59:5" ptrTy .lvalue) "=" appendLeft appendRight))
def appendInc := Stmt.eval (.binary (info "60:5" .int .lvalue) "+=" (field "60:5" count)
  (.lit (info "60:10") 1))
def appendBody := [checkAllocation "58:5",appendWrite,appendInc]
def append : Func := ⟨appendName,[receiver ty,⟨"d7",trackedTy,true⟩],.void,
  .seq [.block appendBody],false⟩

theorem append_def {p : Program} (link : p = App.program) :
    p.funcs.find? (·.name == appendName) = some append := by subst p; rfl

end Theseus.Library.Mini.Source

namespace Theseus.Library.OneField
open Logic
def member (root offset : Nat) (t : Ty) (v : Value) : Block :=
  {storage := .member, size := 1, ty := some t, fill := .uninit
   position := some (root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def replace (m : Memory) (j : Nat) (b : Block) : Memory :=
  {m with blocks := m.blocks.setIfInBounds j (some b)}

def ended (b : Block) := {b with phase := Phase.ended}
variable {p : Program} {m : Memory} {a : Addr} {k : Code} {vs : Stack}
  {t : Ty} {v : Value} {offset root : Nat} {name : String} {body : Stmt}

theorem destroy_member (nz : a.block ≠ 0)
    (present : m.blocks[a.block]? = some (some (member root offset t v)))
    (scalar : Memory.scalarElement t = true) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live k vs (replace m a.block (ended (member root offset t v)))) := by
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,present,member]
  have ok : m.implicitDestruction (.loc a) = .ok m := by
    simp only [Memory.implicitDestruction,Memory.storageAt,present,nz,↓reduceIte,
      Bind.bind,Except.bind]
    cases t <;> first | rfl | cases scalar
  refine To.step (u := .live (.destroyMembers (.loc a) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,valid,destroyObject,ok]
  · simp [RollbackTrace.observe,present]
  refine To.step (u := .live (.endObject (.loc a) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc a) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,present]; rfl
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc a))] = _
  simp only [Memory.finishDestruction,present]
  rfl

end Theseus.Library.OneField

/-! Destruction of a complete record at the start of its allocation.
Ordinary delete schedules the real selected destructor. Its receiver
is active during the body, including for nonvirtual member accesses. -/
namespace Theseus.Library.Method.Direct
open Logic

variable {p : Program} {m : Memory} {a : Addr} {b : Block} {cls name : String}
  {j : Nat} {k : Code} {vs : Stack} {i : Info} {code : Stmt}

def during (m : Memory) (a : Addr) (b : Block) :=
  OneField.replace m a.block {b with phase := .destroying}

def cleanup (a : Addr) (k : Code) :=
  Instr.drop :: .destroyMembers (.loc a) :: .barrier :: k

theorem destroying (h : Direct m a b cls) :
    Direct (during m a b) a {b with phase := .destroying} cls :=
  ⟨h.nz,by simp [during,OneField.replace,(Array.getElem?_eq_some_iff.mp h.present).choose],
    h.bound,h.ty,.inr (.inl rfl),h.elems,h.derived,h.site,h.runtime⟩

theorem destroy (h : Direct m a b cls) (zero : a.index = 0) (live : b.phase = .live)
    (ok : b.owedAt = none) (named : name.isEmpty = false)
    (defn : p.funcs.find? (·.name == name) =
      some ⟨name,[⟨"this",.ptr (.record cls),false⟩],.void,code,true⟩)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy name (.loc a) :: k) vs m)
      (.live (.exec code :: .endCall name .void :: .barrier :: cleanup a k)
        vs (frame cls a .none (during m a b))) [.entered ⟨a,b.generation,name⟩] := by
  have storage : m.storageAt a = .ok b := by simp [Memory.storageAt,h.nz,h.present]
  have beginLife : m.beginDestruction (.loc a) = .ok (during m a b) := by
    simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind,zero,live]
    rfl
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,h.present,ok]
  have noexcept : p.funcs.any (fun f => f.name == name && f.nonThrowing) = true :=
    List.any_eq_true.mpr ⟨_,List.mem_of_find?_eq_some defn,by simp⟩
  have size : (during m a b).blocks.size = m.blocks.size := by simp [during,OneField.replace]
  have enter := enterFunction_eq (arg := .none) (a := a) (cls := cls)
    (fn := name) (result := .void) (code := code) (barrier := true)
    (m := during m a b) (setup := []) (k := cleanup a k) (vs := vs) defn
    h.runtime (by rw [size]; exact room) trivial h.destroying.recordName
  refine Segment.one ?_ ?_
  · change [autoDestroy p name (.loc a) k vs m] = _
    simp only [autoDestroy,valid,destroyObject,named,Bool.false_eq_true,↓reduceIte,
      beginLife,noexcept,h.destroying.address,Bind.bind,Except.bind]
    change [(match enterFunction p name (.ptr a :: Arg.none.values)
      (cleanup a k) vs (during m a b) [] with
      | .ok u => u
      | .error f => .final (.fault f))] = _
    rw [enter]
    rfl
  · have seen := (h.destroying.inside (arg := .none)).present
    change (frame cls a .none (during m a b)).blocks[a.block]? = _ at seen
    simp only [RollbackTrace.observe,h.present,seen,named,live]
    rfl

theorem delete (h : Direct m ⟨j,0⟩ b cls) (live : b.phase = .live)
    (dynamic : b.storage = .dynamic false) (dtor : b.destructor = some name) :
    To p (.live (.free i false :: k) (.ptr ⟨j,0⟩ :: vs) m)
      (.live (.destroy name (.loc ⟨j,0⟩) :: k) (.unit :: vs) m) := by
  let a : Addr := ⟨j,0⟩
  have nz : j ≠ 0 := h.nz
  have ne : (a == Addr.null) = false := by
    change (j == 0 && true) = false
    simp [nz]
  have ptr : deletionPointer p m (.ptr a) = .ok (.ptr a) := by
    have sub : m.isBaseSubobject (.ptr a) = .ok false := by
      simp only [a,Memory.isBaseSubobject,h.receiver,Bind.bind,Except.bind,
        Pure.pure,Except.pure,h.derived]
      rfl
    have neq : (Value.ptr a == Value.ptr .null) = false := ne
    simp only [deletionPointer,sub,neq,Bool.false_eq_true,↓reduceIte]
    rfl
  let target : Checked (Option (Addr × Block)) := do
    if a == .null then return none
    let block ← m.storageAt a
    if block.phase == .destroying then throw (.ub "destructor already running")
    if block.phase != .live || block.storage != .dynamic false then
      throw (.ub "mismatched or invalid delete")
    return some (a,block)
  have storage : m.storageAt a = .ok b := by simp [a,Memory.storageAt,nz,h.present]
  have hit : target = .ok (some (a,b)) := by
    simp only [target,ne,storage,Bind.bind,Except.bind,Pure.pure,Except.pure,
      Bool.false_eq_true,↓reduceIte,live,dynamic]
    rfl
  have found : m.deleting (.ptr a) = .ok (some (name,.loc a)) := by
    change (do
      let some (d,c) ← target | return none
      return c.destructor.map (fun name => (name,Value.loc d)) :
        Checked (Option (String × Value))) = _
    rw [hit]
    simp [Bind.bind,Except.bind,Pure.pure,Except.pure,dtor]
  refine Segment.one ?_ rfl
  change [deallocate p i false k (.ptr a :: vs) m] = _
  simp [deallocate,pop,ptr,found,checked,Bind.bind,Except.bind,Pure.pure,Except.pure,a]

end Theseus.Library.Method.Direct

/-! End two scalar members in reverse construction order. Their storage
remains present until the complete object's end instruction releases
the root and both subobjects. -/
namespace Theseus.Library.TwoFields
open Logic OneField

def erase (m : Memory) (root : Nat) : Memory :=
  {m with blocks := ((m.blocks.setIfInBounds root none).setIfInBounds
    (root+1) none).setIfInBounds (root+2) none}

def owns (root j : Nat) := root ≤ j ∧ j ≤ root+2

variable {m : Memory} {j root : Nat} {b : Block} {a d : String}
  {i l : Nat} {t u : Ty} {v w : Value} {p : Program} {k : Code} {vs : Stack}

@[simp] theorem size : (erase m root).blocks.size = m.blocks.size := by simp [erase]

theorem dead (bound : root+2 < m.blocks.size) (inside : owns root j) :
    (erase m root).blocks[j]? = some none := by
  unfold owns at inside
  have eq : j = root ∨ j = root+1 ∨ j = root+2 := by omega
  rcases eq with eq|eq|eq <;> subst j <;>
    simp [erase,bound,show root+1 < m.blocks.size by omega,show root < m.blocks.size by omega]

theorem other (outside : ¬owns root j) : (erase m root).blocks[j]? = m.blocks[j]? := by
  unfold owns at outside
  simp [erase,show root+2 ≠ j by omega,show root+1 ≠ j by omega,show root ≠ j by omega]

theorem erased (inside : owns root j) (c : Block) :
    erase (replace m j c) root = erase m root := by
  unfold erase replace
  congr 1
  apply Array.ext_getElem?
  intro n
  unfold owns at inside
  simp only [Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
  repeat' first | rfl | omega | split

structure Shape (b : Block) (root : Nat) (a d : String) (i l : Nat) : Prop where
  complete : b.storage ≠ .member
  whole : b.whole = none
  elems : b.elements = none
  pending : b.pending = none
  fields : b.fields = [⟨a,false,some ⟨root+1,0⟩,i⟩,⟨d,false,some ⟨root+2,0⟩,l⟩]

theorem release (shape : Shape b root a d i l)
    (header : m.blocks[root]? = some (some b))
    (first : m.blocks[root+1]? = some (some (ended (member root i t v))))
    (last : m.blocks[root+2]? = some (some (ended (member root l u w)))) :
    m.finishDestruction (.loc ⟨root,0⟩) = erase m root := by
  simp only [Memory.finishDestruction,header,ite_eq_right shape.complete]
  change Memory.mk (Memory.retire m.blocks.size m.blocks root) m.scopes = _
  have bound := (Array.getElem?_eq_some_iff.mp last).choose
  obtain ⟨fuel,size⟩ : ∃ fuel, m.blocks.size = fuel+1+1 := ⟨m.blocks.size-2,by omega⟩
  rw [size,Memory.retire,header]
  simp only [shape.whole,shape.elems,shape.pending,shape.fields]
  change Memory.mk (Memory.retire (fuel+1) (Memory.retire (fuel+1)
    (m.blocks.setIfInBounds root none) (root+1)) (root+2)) m.scopes = _
  have left : (m.blocks.setIfInBounds root none)[root+1]? =
      some (some (ended (member root i t v))) := by simp [first]
  have right : ((m.blocks.setIfInBounds root none).setIfInBounds (root+1) none)[root+2]? =
      some (some (ended (member root l u w))) := by simp [last]
  have leftErase : Memory.retire (fuel+1) (m.blocks.setIfInBounds root none) (root+1) =
      (m.blocks.setIfInBounds root none).setIfInBounds (root+1) none := by
    rw [Memory.retire,left]; rfl
  rw [leftErase]
  change Memory.mk (Memory.retire (fuel+1) ((m.blocks.setIfInBounds root none).setIfInBounds
    (root+1) none) (root+2)) m.scopes = _
  rw [Memory.retire,right]
  rfl

theorem teardown (shape : Shape b root a d i l)
    (header : m.blocks[root]? = some (some b))
    (first : m.blocks[root+1]? = some (some (member root i t v)))
    (last : m.blocks[root+2]? = some (some (member root l u w)))
    (st : Memory.scalarElement t = true) (su : Memory.scalarElement u = true) :
    To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m)
      (.live k vs (erase m root)) := by
  refine To.step (u := .live (.destroy "" (.loc ⟨root+2,0⟩) ::
    .destroy "" (.loc ⟨root+1,0⟩) :: .endObject (.loc ⟨root,0⟩) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc ⟨root,0⟩) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,header,shape.elems,shape.fields]
    simp [Memory.fieldActions,guard,List.filterMap_cons,last,first,member]
    rfl
  let mid := replace m (root+2) (ended (member root l u w))
  have old : mid.blocks[root+1]? = some (some (member root i t v)) := by simp [mid,replace,first]
  refine (destroy_member (a := ⟨root+2,0⟩) (by simp) last su).trans ?_
  refine (destroy_member (a := ⟨root+1,0⟩) (by simp) old st).trans ?_
  let out := replace mid (root+1) (ended (member root i t v))
  have hdr : out.blocks[root]? = some (some b) := by simp [out,mid,replace,header]
  have x : out.blocks[root+1]? = some (some (ended (member root i t v))) := by
    simp [out,replace,(Array.getElem?_eq_some_iff.mp old).choose]
  have y : out.blocks[root+2]? = some (some (ended (member root l u w))) := by
    simp [out,mid,replace,(Array.getElem?_eq_some_iff.mp last).choose]
  refine Segment.one ?_ rfl
  change [State.live k vs (out.finishDestruction (.loc ⟨root,0⟩))] = _
  rw [release shape hdr x y]
  unfold out mid
  rw [erased (by simp [owns]),erased (by simp [owns])]

end Theseus.Library.TwoFields

/-! The two controlled failures are separate ordinary C++ methods.
Their source locations, fields and thrown numbers differ. -/
namespace Theseus.Library.Mini
namespace Charge
open Source

def param : Charge → Param
  | .allocation => allocations
  | .copy => copies

structure Positions where
  test : String
  zero : String
  raise : String
  code : String
  positive : String
  rhs : String
  change : String
  one : String

def pos : Charge → Positions
  | .allocation => ⟨"13:9","13:24","13:27","13:33","14:9","14:23","14:26","14:41"⟩
  | .copy => ⟨"17:9","17:19","17:22","17:28","18:9","18:18","18:21","18:31"⟩

variable (c : Charge)

def test (op lhs rhs : String) :=
  Expr.binary (info lhs .bool) op (load lhs c.param planTy) (.lit (info rhs) 0)

def failure := Stmt.block [.eval (.raise (info c.pos.raise .void)
  (some (.lit (info c.pos.code) c.code)))]

def reduce := Stmt.block [.eval (.binary (info c.pos.change .int .lvalue) "-="
  (field c.pos.change c.param planTy) (.lit (info c.pos.one) 1))]

def check := Stmt.branch (c.test "==" c.pos.test c.pos.zero) c.failure .skip
def spend := Stmt.branch (c.test ">" c.pos.positive c.pos.rhs) c.reduce .skip
def body := Stmt.seq [.block [c.check,c.spend]]
def method : Func := ⟨c.name,[receiver planTy],.void,c.body,false⟩

theorem definition {p : Program} (link : p = App.program) :
    p.funcs.find? (·.name == c.name) = some c.method := by
  subst p; cases c <;> rfl

end Charge
end Theseus.Library.Mini

/-! Layout is independent of current scalar and pointer values. The shared
plan is a live object outside the vector footprint. Each allocated item
has a separate dynamic root, two members and a destructor. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic

def Field (m : Memory) (j root offset : Nat) (t : Ty) :=
  ∃ v, m.blocks[j]? = some (some (OneField.member root offset t v))

structure PlanLayout (m : Memory) (q : Plan) : Prop where
  direct : Method.Direct m q.loc (q.header .live) planCls
  allocations : Field m q.allocations.block q.root 0 .int
  copies : Field m q.copies.block q.root 4 .int
  destroyed : Field m q.destroyed.block q.root 8 .int

structure VectorLayout (m : Memory) (s : Site) (phase := Phase.live) : Prop where
  direct : Method.Direct m s.loc (s.header phase) cls
  plan : Field m s.plan.block s.root 0 (.ptr planTy)
  data : Field m s.data.block s.root 8 tableTy
  count : Field m s.count.block s.root 16 .int
  capacity : Field m s.capacity.block s.root 20 .int

structure ItemLayout (m : Memory) (x : Item) (phase := Phase.live) : Prop where
  direct : Method.Direct m x.loc (x.header phase) trackedCls
  payload : Field m x.payload.block x.root 0 .int
  plan : Field m x.plan.block x.root 8 (.ptr planTy)

structure Layout (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  vector : VectorLayout m s phase
  plan : PlanLayout m q.plan
  items : ∀ x ∈ q.items, ItemLayout m x
  zero : q.cap = 0 → q.table = 0
  table : q.cap ≠ 0 → Simple m q.table
  legal : q.Legal
  external : ∀ j, q.owns s j → ¬ q.plan.owns j
  distinct : ∀ j, s.owns j → ¬ q.dynamic j

variable {m out : Memory} {s : Site} {q : State} {r : Plan} {x : Item} {phase : Phase}
  {a : Addr} {b : Block} {name : String} {j root offset : Nat} {t : Ty}

theorem slot_at {v : Value} (ok : Valid m (cellKey a) (.cell 0 t .live v)) :
    ∃ b, Slot m a b 0 t .live v := by
  cases a
  cases ok with
  | @element _ b _ _ _ _ slot => exact ⟨b,slot⟩

theorem Field.slot {v : Value} (h : Field m j root offset t)
    (ok : Valid m (cellKey ⟨j,0⟩) (.cell 0 t .live v)) :
    Slot m ⟨j,0⟩ (OneField.member root offset t v) 0 t .live v := by
  obtain ⟨b,slot⟩ := slot_at ok
  obtain ⟨w,hw⟩ := h
  cases Option.some.inj (Option.some.inj (slot.present.symm.trans hw))
  have eq : w = v := slot.stored
  subst w
  exact slot

def Kept (m out : Memory) (j : Nat) : Prop :=
  j < m.blocks.size → out.blocks[j]? = m.blocks[j]?

theorem Field.keep (h : Field m j root offset t) (same : Kept m out j) :
    Field out j root offset t := by
  obtain ⟨v,hv⟩ := h
  exact ⟨v,(same (Array.getElem?_eq_some_iff.mp hv).choose).trans hv⟩

theorem kept_direct (h : Method.Direct m a b name) (same : Kept m out a.block)
    (rt : out.constantFloor = none) : Method.Direct out a b name :=
  h.transport (same (Array.getElem?_eq_some_iff.mp h.present).choose) rt

theorem PlanLayout.transport (l : PlanLayout m r) (keep : ∀ j, r.owns j → Kept m out j)
    (rt : out.constantFloor = none) : PlanLayout out r := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.allocations.keep (keep _ ?_),
    l.copies.keep (keep _ ?_),l.destroyed.keep (keep _ ?_)⟩ <;>
    simp [Plan.owns,Plan.loc,Plan.allocations,Plan.copies,Plan.destroyed]

theorem VectorLayout.transport (l : VectorLayout m s phase) (keep : ∀ j, s.owns j → Kept m out j)
    (rt : out.constantFloor = none) : VectorLayout out s phase := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.plan.keep (keep _ ?_),l.data.keep (keep _ ?_),
    l.count.keep (keep _ ?_),l.capacity.keep (keep _ ?_)⟩ <;>
    simp [Site.owns,Site.loc,Site.plan,Site.data,Site.count,Site.capacity]

theorem ItemLayout.transport (l : ItemLayout m x phase) (keep : ∀ j, x.owns j → Kept m out j)
    (rt : out.constantFloor = none) : ItemLayout out x phase := by
  refine ⟨kept_direct l.direct (keep _ ?_) rt,l.payload.keep (keep _ ?_),l.plan.keep (keep _ ?_)⟩ <;>
    simp [Item.owns,Item.loc,Item.payload,Item.plan]

theorem Layout.transport (l : Layout m s q phase)
    (keep : ∀ j, q.owns s j ∨ q.plan.owns j → Kept m out j)
    (rt : out.constantFloor = none) : Layout out s q phase := by
  refine ⟨l.vector.transport (fun j h => keep j (.inl (.inl h))) rt,
    l.plan.transport (fun j h => keep j (.inr h)) rt,?_,l.zero,?_,l.legal,l.external,l.distinct⟩
  · intro x mem
    exact (l.items x mem).transport
      (fun j h => keep j (.inl (.inr (.inr ⟨x,mem,h⟩)))) rt
  · intro nonempty
    obtain ⟨_,b,hb,plain⟩ := l.table nonempty
    exact ⟨rt,b,(keep _ (.inl (.inr (.inl ⟨nonempty,rfl⟩)))
      (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,plain⟩

theorem Layout.runtime (l : Layout m s q phase) : m.constantFloor = none := l.vector.direct.runtime

theorem Layout.extend (l : Layout m s q phase) (keep : ∀ j, Kept m out j)
    (rt : out.constantFloor = none) : Layout out s q phase :=
  l.transport (fun j _ => keep j) rt

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris

structure PlanAt (m : Memory) (q : Plan) (b : Budget) : Prop where
  layout : PlanLayout m q
  allocations : Slot m q.allocations (OneField.member q.root 0 .int (.num b.allocations))
    0 .int .live (.num b.allocations)
  copies : Slot m q.copies (OneField.member q.root 4 .int (.num b.copies))
    0 .int .live (.num b.copies)
  destroyed : Slot m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed))
    0 .int .live (.num b.destroyed)

variable {γ : GName} {m out : Memory} {q : Plan} {b next : Budget}
  {k : Key} {e : Entry}

theorem PlanAt.transport (h : PlanAt m q b)
    (keep : ∀ j, q.owns j → Kept m out j) (rt : out.constantFloor = none) :
    PlanAt out q b := by
  refine ⟨h.layout.transport keep rt,
    h.allocations.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.allocations.present).choose) rt,
    h.copies.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.copies.present).choose) rt,
    h.destroyed.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.destroyed.present).choose) rt⟩ <;>
    simp [Plan.owns,Plan.allocations,Plan.copies,Plan.destroyed]

end Theseus.Library.Mini

/-! Retired slots appended by nested calls keep the address space
monotone. Previously live scalar slots remain readable and writable. -/
namespace Theseus.Library.Method
open Logic Logic.Indexed

variable {m : Memory} {arg : Arg} {cls : String} {d a : Addr} {b : Block}
  {g count more : Nat} {t : Ty} {v w : Value}

theorem padded_size :
    (padded m count).blocks.size = m.blocks.size + count := Object.holes_size _ _

theorem frame_size :
    (frame cls a arg m).blocks.size = m.blocks.size + arg.cost := by
  cases arg <;> simp [frame,Arg.attach,Arg.cost,Nat.add_assoc]

theorem padded_add :
    padded (padded m count) more = padded m (count+more) := by
  induction more with
  | zero => rfl
  | succ n ih =>
    exact congrArg (fun old => {old with blocks := old.blocks.push none}) ih

theorem slot_pad (h : Slot m d b g t .live v) :
    Slot (padded m count) d b g t .live v :=
  h.transport (Object.holes_at (Array.getElem?_eq_some_iff.mp h.present).choose count) h.runtime

theorem put_pad (h : Slot m d b g t .live v) :
    put (padded m count) d b w = padded (put m d b w) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
    have lt' : d.block < (Object.holes m.blocks count).size := by rw [Object.holes_size]; omega
    have eq := congrArg Memory.blocks ih
    simp only [put,padded,Array.setIfInBounds,lt,lt',↓reduceDIte] at eq
    simp [put,padded,Object.holes,Array.setIfInBounds,Array.set_push,lt,lt',
      Nat.lt_succ_of_lt lt',eq]

theorem put_inside (h : Slot m d b g t .live v) :
    put (padded (body cls a arg m) count) d b w =
      padded (body cls a arg (put m d b w)) count := by
  rw [put_pad (slot h),put_body h]

theorem readThis {p : Program} {i j : Info} (distinct : arg.distinct)
    (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    let mid := padded (body cls a arg m) count
    Eval p (.cast i "LValueToRValue" (.var j "this")) mid (.ptr a) mid := by
  intro mid
  let d : Addr := ⟨m.blocks.size,0⟩
  have name : mid.lookup "this" = .ok (.loc d) := by
    cases arg <;> simp only [Arg.distinct] at distinct
    · rfl
    all_goals
      simp [mid,padded,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm distinct)]
      rfl
  have h : Slot (body cls a arg m) d (self cls a) 0 (.ptr (.record cls)) .live (.ptr a) :=
    ⟨nz,by cases arg <;> simp [d,frame,Memory.enter,Arg.attach,Array.getElem?_push],
      Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  exact eval_read (Eval.var name) (slot_pad h) (by intro eq; cases eq)

end Theseus.Library.Method

/-! Compound assignment reads the left value after computing the right
operand and designating the left slot. The result is the left lvalue.
A checked calculation is required before writing. -/
namespace Theseus.Logic.Indexed

variable {p : Program} {m mid out : Memory} {i : Info} {l r : Expr} {op : String}
  {v w z : Value} {a : Addr} {b : Block} {t : Ty} {g : Nat} {x y : Int}

theorem eval_compound (form : op = "-=" ∨ op = "+=")
    (rhs : Eval p r m v mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g t .live w) (readable : w ≠ .uninit)
    (result : binaryValue out i.ty (op.dropEnd 1).copy w v = .ok z) :
    Eval p (.binary i op l r) m (.loc a) (put out a b z) := by
  have assign : isAssign op = true := by rcases form with rfl|rfl <;> rfl
  have change : (op == "=") = false := by rcases form with rfl|rfl <;> rfl
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i op true :: k) vs m) ?_ ?_ ?_
  · rcases form with rfl|rfl <;> rfl
  · rfl
  refine (rhs _ _).trans ((lhs _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i op true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty op (.loc a) v = .ok (put out a b z,.loc a) := by
    simp [binaryOp,assign,change,slot.modifiable,slot.load readable,result,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem eval_subtract (ty : i.ty = .int)
    (rhs : Eval p r m (.num y) mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g .int .live (.num x)) (fits : Fits (x-y)) :
    Eval p (.binary i "-=" l r) m (.loc a) (put out a b (.num (x-y))) := by
  refine eval_compound (.inl rfl) rhs lhs slot (by simp) ?_
  rw [ty]
  simp [binaryValue, integerOp, arithmetic_int fits, show ("-=".dropEnd 1).copy = "-" by decide +kernel]

theorem eval_increase (ty : i.ty = .int)
    (rhs : Eval p r m (.num y) mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g .int .live (.num x)) (fits : Fits (x+y)) :
    Eval p (.binary i "+=" l r) m (.loc a) (put out a b (.num (x+y))) := by
  refine eval_compound (.inr rfl) rhs lhs slot (by simp) ?_
  rw [ty]
  simp [binaryValue, integerOp, arithmetic_int fits, show ("+=".dropEnd 1).copy = "+" by decide +kernel]

end Theseus.Logic.Indexed
