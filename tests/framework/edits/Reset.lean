import OwnerDestroy
import Theseus.Framework.MemberInitializer
import Theseus.Library.Unique.Reset
import Theseus.Logic.PointerTest

/-! Primitive proofs for the null branch of OwnerCell::reset. The caller
    chooses the statement suffix, stack, receiver, allocation and frame.
    The local root and field, two constructor slots and a destructor slot
    all remain charged after their lifetimes end. -/
namespace OwnerReset
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy

open Theseus.Framework (select Occurrence Definition)

def reset := cpp_select%
  (select Pair.b_declarations (.method "OwnerCell" "reset") (some "void (int *) noexcept"))
def adopt := cpp_select%
  (select Pair.b_declarations (.constructor "OwnerCell") (some "void (int *) noexcept"))

variable {p : Program} {m out : Memory} {s : Unique.Site} {q : Unique.Point} {k : Code} {vs : Stack}
  {i : Info} {e : Expr} {j : Nat}

def temp (m : Memory) : Unique.Site := ⟨"d4",m.blocks.size,m.blocks.size+1⟩
def binding : Param := ⟨"d4",.record dropB.owner,false⟩
def named (m : Memory) : Scope :=
  {names := [(binding.id,(temp m).loc)],owned := [m.blocks.size]}
def scheduled (m : Memory) : Scope :=
  {named m with exits := [(dropB.call.key,.loc (temp m).loc)]}
def adopted (m : Memory) (q : Unique.Point) : Memory :=
  ⟨Object.holes ((m.blocks.push (some ((cell (temp m)).header .live))).push
      (some ((temp m).image q))) 2,scheduled m :: m.scopes⟩

theorem adopted_size (m : Memory) (q : Unique.Point) :
    (adopted m q).blocks.size = m.blocks.size + 4 := by
  simp [adopted,Object.holes_size,Nat.add_assoc]

theorem adopted_prior (lt : j < m.blocks.size) :
    (adopted m q).blocks[j]? = m.blocks[j]? := by
  unfold adopted
  rw [Object.holes_at (by simp; omega)]
  simp [Array.getElem?_push,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

theorem current (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (target : Unique.Target m q) : Ready (adopted m q) (temp m) q := by
  have field : (adopted m q).blocks[(temp m).member]? = some (some ((temp m).image q)) := by
    simp only [adopted,temp]
    rw [Object.holes_at (by simp)]
    simp only [Array.getElem?_push,Array.size_push,↓reduceIte]
  refine ⟨nz,Nat.lt_succ_self _,?_,⟨Nat.succ_ne_zero _,field,Nat.zero_lt_one,rfl,rfl,rfl,
    rfl,Unique.ptr_shape q,rt⟩,target.transport (fun _ _ lt => adopted_prior lt)⟩
  simp only [adopted,temp]
  rw [Object.holes_at (by simp; omega)]
  simp [Array.getElem?_push]

theorem queued (ready : Ready (adopted m q) (temp m) q) :
    To p (.live (.leave :: k) vs (adopted m q))
      (.live (.destroy dropB.call.key (.loc (temp m).loc) :: .expire :: k) vs (adopted m q)) := by
  have active : (adopted m q).blocks[m.blocks.size]? = some (some ((cell (temp m)).header .live)) :=
    ready.header
  have same : (Value.loc (temp m).loc == Value.loc ⟨m.blocks.size,0⟩) = true := by
    change (m.blocks.size == m.blocks.size && (0 : Nat) == 0) = true
    simp
  have action : (adopted m q).actions = [(dropB.call.key,.loc (temp m).loc)] := by
    have sc : (adopted m q).scopes = scheduled m :: m.scopes := rfl
    simp only [Memory.actions,sc,scheduled,named,show (temp m).loc.block = m.blocks.size by rfl,
      active,List.filter_cons,List.filter_nil]
    change Memory.interleaveExits [m.blocks.size] [(dropB.call.key,.loc (temp m).loc)] = _
    simp only [Memory.interleaveExits,same,↓reduceIte]
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode (adopted m q) ++ k) vs _] = _
  rw [cleanupCode,action]
  rfl

private theorem recovered (target : Unique.Target m q)
    (gone : Unique.Destroyed (temp m) q (adopted m q) out) :
    out.blocks = Object.holes (Unique.dispose m q).blocks 5 := by
  have count := gone.size
  rw [adopted_size] at count
  have size := Unique.dispose_size m q
  apply Array.ext_getElem?
  intro j
  by_cases hi : j < out.blocks.size
  · by_cases old : j < m.blocks.size
    · rw [Object.holes_at (by omega)]
      by_cases hit : q = some j
      · exact (gone.expired _ (.inr hit)).trans (target.disposed hit).symm
      have apart : ¬ ((temp m).ownsBlock j ∨ q = some j) := by
        simp [Unique.Site.ownsBlock,temp,hit,Nat.ne_of_lt old,Nat.ne_of_lt (Nat.lt_succ_of_lt old)]
      rw [gone.other _ (by rw [adopted_size]; omega) apart,adopted_prior old,
        Unique.dispose_other _ hit]
    rw [show (Object.holes (Unique.dispose m q).blocks 5)[j]? = some none from
      (Changes.holes (Unique.dispose m q) 5 (fun _ => False)).retired _ (by omega)
        (by simp only [Object.holes_size]; omega)]
    by_cases localId : (temp m).ownsBlock j
    · exact gone.expired _ (.inl localId)
    by_cases last : j = (adopted m q).blocks.size
    · exact last.symm ▸ gone.retired
    have mid : j < (adopted m q).blocks.size := by rw [adopted_size] at *; omega
    have lo : m.blocks.size + 2 ≤ j := by
      simp only [temp,Unique.Site.ownsBlock] at localId
      omega
    have miss : q ≠ some j := by
      intro eq
      subst q
      exact old (Unique.Target.bound target)
    rw [gone.other _ mid (not_or.mpr ⟨localId,miss⟩)]
    let base := ((m.blocks.push (some ((cell (temp m)).header .live))).push
      (some ((temp m).image q)))
    exact (Changes.holes ⟨base,m.scopes⟩ 2 (fun _ => False)).retired _
      (by simpa [base] using lo) mid
  · rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none
      (by rw [Object.holes_size]; omega)]

theorem expired (target : Unique.Target m q)
    (gone : Unique.Destroyed (temp m) q (adopted m q) out) :
    To p (.live (.expire :: k) vs out)
      (.live k vs (Method.padded (Unique.dispose m q) 5)) := by
  have root : out.blocks[m.blocks.size]? = some none := gone.expired _ (.inl (.inl rfl))
  have dead : Memory.retire out.blocks.size out.blocks m.blocks.size = out.blocks := by
    cases out.blocks.size <;> simp [Memory.retire,root]
  have leave : out.leave = Method.padded (Unique.dispose m q) 5 := by
    have sc : out.scopes = scheduled m :: m.scopes := gone.scopes
    have scopes : (Unique.dispose m q).scopes = m.scopes := by cases q <;> rfl
    simp only [Memory.leave,sc,scheduled,named,List.foldl_cons,List.foldl_nil,root,
      Memory.expire,dead,Method.padded,scopes]
    rw [recovered target gone]
  rw [← leave]
  exact Segment.one rfl rfl

namespace Source
def info (pos : String) (ty := Ty.ptr .int) (cat := Cat.prvalue) : Info :=
  ⟨ty,cat,"examples/deterministic/b/owner.hpp:" ++ pos⟩
def read (pos id : String) (ty := Ty.ptr .int) :=
  Expr.cast (info pos ty) "LValueToRValue" (.var (info pos ty .lvalue) id)
def null (pos : String) :=
  Expr.cast (info pos) "NullToPointer" (.lit (info pos (.ptr .void)) 0)
def member (pos : String) :=
  Expr.member (info pos (.ptr .int) .lvalue)
    (.unary (info pos (.record dropB.owner) .lvalue) "*" false
      (read pos "this" (.ptr (.record dropB.owner)))) ptrB.field.id
def node (path : List Nat) := (Occurrence.Node.stmt reset.fn.body).atPath path
def expr (path : List Nat) : Option Expr := match node path with
  | some (.expr e) => some e
  | _ => none
def stmt (path : List Nat) : Option Stmt := match node path with
  | some (.stmt s) => some s
  | _ => none
def guard := (expr [0,0,0]).get (by rfl)
def branch := (stmt [0,0,1]).get (by rfl)
def decl := (stmt [0,0,1,0]).get (by rfl)
def clear := (stmt [0,0,1,1]).get (by rfl)
def arg := (expr [0,0,1,0,0,0,0]).get (by rfl)
def here := ((expr [0,0,1,0,0,0]).get (by rfl)).info
def ctor := adopt.fn.body

def remaining (f : Func) := match f.body with
  | .seq [.block (_ :: ss)] => ss
  | _ => []
def rest := remaining reset.fn

theorem shape :
    guard = .binary (info "25:9" .bool) "==" (read "25:9" "d3") (null "25:24") ∧
    branch = .block [decl,clear,.ret none] ∧
    decl = .seq [.decl binding (.construct here adopt.key [arg])] ∧
    arg = .cast (info "26:26") "LValueToRValue" (member "26:26") ∧
    clear = .eval (.binary (info "27:7" (.ptr .int) .lvalue) "="
      (member "27:7") (null "27:13")) ∧
    ctor = .seq [.fieldInit ptrB.field (read "8:51" "d0"),.block []] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def method (ss : List Stmt) : Func :=
  ⟨reset.key,[⟨"this",.ptr (.record dropB.owner),false⟩,⟨"d3",.ptr .int,false⟩],.void,
    .seq [.block (.branch guard branch .skip :: ss)],true⟩

/-- Re-select both declarations in the current import. The unvisited
    replacement statements are a parameter, never assumed unchanged. -/
structure Selected (p : Program) (ss : List Stmt) where
  labels : Declarations p
  operation : Definition p
  construction : Definition p
  lookup : select labels (.method "OwnerCell" "reset") (some "void (int *) noexcept") =
    .ok operation
  constructorLookup : select labels (.constructor "OwnerCell") (some "void (int *) noexcept") =
    .ok construction
  name : operation.key = reset.key
  entry : p.funcs[4]? = some operation.fn
  form : operation.fn = method ss
  ctorName : construction.key = adopt.key
  ctorEntry : p.funcs[0]? = some construction.fn
  ctorForm : construction.fn = adopt.fn
  layout : p.records.filter (·.name == dropB.owner) = [dropB.record]

def selected : Selected Pair.b rest :=
  ⟨Pair.b_declarations,reset,adopt,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {ss : List Stmt}

theorem Selected.lookupReset (h : Selected p ss) :
    p.funcs.find? (·.name == reset.key) = some (method ss) := by
  rw [← h.name,h.operation.found,h.form]

theorem Selected.lookupCtor (h : Selected p ss) :
    p.funcs.find? (·.name == adopt.key) = some adopt.fn := by
  rw [← h.ctorName,h.construction.found,h.ctorForm]

theorem Selected.paths (h : Selected p ss) :
    let root := Occurrence.Node.stmt h.operation.fn.body
    root.atPath [0,0,0] = some (.expr guard) ∧
    root.atPath [0,0,1] = some (.stmt branch) ∧
    root.atPath [0,0,1,0] = some (.stmt decl) ∧
    root.atPath [0,0,1,1] = some (.stmt clear) ∧
    root.atPath [0,0,1,0,0,0,0] = some (.expr arg) ∧
    h.construction.fn.body = ctor ∧ remaining h.operation.fn = ss := by
  rw [h.form,h.ctorForm]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem evalNull (pos : String) : Eval p (null pos) m (Unique.ptr none) m :=
  Eval.cast Eval.lit (by decide) rfl
end Source

variable {ss : List Stmt}

def replacement := Method.Arg.pointer "d3" .null
abbrev inside (m : Memory) (s : Unique.Site) := Method.body dropB.owner s.loc replacement m

theorem direct (h : Ready m s q) : Method.Direct m s.loc ((cell s).header .live) dropB.owner :=
  ⟨h.nz,h.header,Nat.zero_lt_succ 0,rfl,.inl rfl,rfl,rfl,rfl,h.field.runtime⟩

theorem test (h : Ready m s q) :
    Eval p Source.guard (inside m s) (boolean true) (inside m s) := by
  have same : (inside m s).unspecifiedEq .null .null = false := by
    unfold Memory.unspecifiedEq
    cases (inside m s).completeExtent Addr.null.block <;> simp
  exact Eval.pointer_compare (fun _ _ => rfl) (Method.pointer h.field.runtime)
    (Source.evalNull "25:24") same same rfl

def endCall (k : Code) : Code := .endCall reset.key .void :: .barrier :: k
def suffix (rest : List Stmt) (k : Code) : Code :=
  rest.map Instr.exec ++ .leave :: endCall k

/-- A caller may use either argument permutation. Both evaluation orders
    for the null test select the same branch and reserve no further slots. -/
theorem enter (src : Source.Selected p ss) {order : List Nat} {stack : Stack}
    (h : Ready m s q) (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (.exec Source.decl :: .exec Source.clear :: .exec (.ret none) :: .leave ::
        suffix ss k) vs (inside m s).enter) := by
  have this := direct h
  refine (Method.enter_checked (arg := replacement) rfl src.lookupReset (ordinary _ _)
    this.runtime room trivial this.mostDerived (this.checkCall (.inl rfl)) this.recordName
    args).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval Source.guard ::
    .choose Source.guard.info [.exec Source.branch] [.exec .skip] :: suffix ss k)
      vs (inside m s)) rfl rfl ?_
  exact (test h _ _).trans (To.step rfl rfl Arguments.block)

def raw : Block :=
  {storage := .auto, size := 1, ty := some binding.ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some binding.id}
def reserved (m : Memory) : Memory := ⟨m.blocks.push (some raw),named m :: m.scopes⟩

theorem depth (m : Memory) (s : Unique.Site) : (inside m s).blocks.size = m.blocks.size + 2 := by
  simp [inside,replacement,Method.body,Method.frame,Method.Arg.attach,Memory.enter]

structure Access (m : Memory) (s : Unique.Site) (next : Memory) : Prop where
  runtime : next.constantFloor = none
  prior : ∀ j : Nat, j < (inside m s).blocks.size → next.blocks[j]? = (inside m s).blocks[j]?
  lookup : next.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩)

theorem Access.reserved (h : Ready m s q) : Access m s (OwnerReset.reserved (inside m s)) :=
  ⟨Method.runtime (arg := replacement) (cls := dropB.owner) (a := s.loc) h.field.runtime,
    fun j lt => by simp [OwnerReset.reserved,Array.getElem?_push,Nat.ne_of_lt lt],rfl⟩

theorem Access.adopted (h : Ready m s q) : Access m s (OwnerReset.adopted (inside m s) q) :=
  ⟨Method.runtime (arg := replacement) (cls := dropB.owner) (a := s.loc) h.field.runtime,
    fun _ lt => adopted_prior lt,rfl⟩

theorem Access.read (h : Ready m s q) (a : Access m s out) (pos : String) :
    Eval p (Source.member pos) out (.loc s.field) out ∧
      Slot out s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) := by
  have old (j : Nat) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (a.prior j (by rw [depth]; omega)).trans (Method.prior lt)
  have this := (direct h).transport (old _ (Nat.lt_trans h.before h.bound)) a.runtime
  have receiver : out.blocks[m.blocks.size]? = some (some (Method.self dropB.owner s.loc)) :=
    (a.prior _ (by rw [depth]; omega)).trans (by
      simp [inside,Method.body,Memory.enter,Method.frame,replacement,Method.Arg.attach,
        Array.getElem?_push])
  have load : out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr s.loc) := by
    have nonzero : m.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt h.bound)
    simp only [Memory.load,Memory.element,Memory.storageAt,nonzero,receiver,↓reduceIte]
    rfl
  exact ⟨Eval.member (Eval.dereference (Eval.cast (Eval.var a.lookup) (by decide) load)
    this.designate) (this.member (f := ⟨ptrB.field.id,false,some s.field,0⟩) rfl rfl),
    h.field.transport (old _ h.bound) a.runtime⟩

def initCode (m : Memory) (k : Code) : Code :=
  .initLocal Source.here binding (temp m).loc :: k

theorem reserve (h : Ready m s q) (room : m.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec Source.decl :: k) vs (inside m s).enter)
      (.live (.construct Source.here adopt.key [0] :: initCode (inside m s) k)
        (Unique.ptr q :: vs) (reserved (inside m s))) := by
  let mem := inside m s
  have start : mem.enter.reserveLocal binding = .ok (reserved mem,(temp mem).loc) := by
    have limit : ¬2147483648 ≤ mem.blocks.size := by unfold mem; rw [depth]; omega
    simp [Memory.reserveLocal,Memory.reserve,Memory.enter,limit]
    rfl
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct Source.here adopt.key [Source.arg]) ::
      initCode mem k) vs (reserved mem)) ?_ rfl ?_
  · change [startLocal binding (.construct Source.here adopt.key [Source.arg]) k vs mem.enter] = _
    simp only [startLocal,start]
    rfl
  obtain ⟨access,field⟩ := (Access.reserved h).read (p := p) h "26:26"
  have read : Eval p Source.arg (reserved mem) (Unique.ptr q) (reserved mem) :=
    eval_read access field (Unique.ptr_readable q)
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => exact read _ _
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[(Source.arg,0)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact read _ _
open Theseus.Framework (Destination Extension)

def destination (m : Memory) : Destination :=
  ⟨dropB.owner,binding.id,ptrB.field.id,dropB.call.key,.int,m.blocks.size,{},m.scopes⟩

theorem constructor (src : Source.Selected p ss) (m : Memory) (q : Unique.Point) :
    (destination m).Constructor p adopt.key (.pointer "d0" (Unique.pointAddr q))
      (Source.read "8:51" "d0") :=
  ⟨src.lookupCtor,by
      change p.records.find? (·.name == dropB.owner) = some dropB.record
      rw [← List.head?_filter,src.layout]; rfl,
    by change Memory.layout p.records (p.records.length+1) dropB.record.fields = _; rfl,
    rfl,rfl,rfl,by decide,
    by change "d0" ≠ "this"; decide,fun _ _ _ => rfl⟩

theorem published (m : Memory) (q : Unique.Point) :
    (destination m).published (reserved m) (Unique.ptr q) 2 = adopted m q := by
  simp [Destination.published,Destination.registered,Destination.named,Destination.site,
    Destination.loc,destination,reserved,Memory.schedule,Array.setIfInBounds,Array.set_push]
  rfl

theorem construct (src : Source.Selected p ss) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size + 4 ≤ 2^31) :
    To p (.live (.construct Source.here adopt.key [0] :: initCode m k)
        (Unique.ptr q :: vs) (reserved m)) (.live k vs (adopted m q)) := by
  have pending : (destination m).Reserved (reserved m) :=
    ⟨nz,rfl,by simp [reserved,destination]; rfl,rt⟩
  rw [← published,Unique.point_ptr]
  exact Destination.build (.pointer "d0" (Unique.pointAddr q)) (reserved m) (Unique.pointAddr q)
    0 pending (constructor src m q) rfl rfl trivial
    (by simp [reserved,Method.Arg.cost]; omega) (.inl rfl) pending
    (Destination.pointerInput pending)

theorem writeField (h : Ready m s q) :
    Exec p Source.clear (adopted (inside m s) q)
      (adopted (inside (Unique.set m s q none) s) q) := by
  obtain ⟨lhs,field⟩ := (Access.adopted h).read (p := p) h "27:7"
  have step := eval_assign (i := Source.info "27:7" (.ptr .int) .lvalue)
    (Source.evalNull "27:13") lhs field
  have lt : s.field.block < (inside m s).blocks.size := by
    rw [depth]
    exact Nat.lt_add_right _ h.bound
  have keep : put (adopted (inside m s) q) s.field (s.image q) (Unique.ptr none) =
      adopted (inside (Unique.set m s q none) s) q := by
    unfold Unique.set inside
    rw [← Method.put_body h.field]
    unfold inside at lt
    generalize Method.body dropB.owner s.loc replacement m = base at lt ⊢
    have same : temp (put base s.field (s.image q) (Unique.ptr none)) = temp base := by
      simp [temp,put]
    simp only [adopted,scheduled,named,same]
    simp [put,Object.holes,Array.setIfInBounds,Array.set_push,lt,
      show s.field.block < base.blocks.size + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 + 1 by omega,
      show s.field.block < base.blocks.size + 1 + 1 + 1 + 1 by omega]
  rw [keep] at step
  exact Exec.discard step

def cleared (m : Memory) (s : Unique.Site) (q : Unique.Point) := inside (Unique.set m s q none) s

theorem cleared_size (m : Memory) (s : Unique.Site) (q : Unique.Point) :
    (cleared m s q).blocks.size = m.blocks.size + 2 := by
  rw [cleared,depth]
  simp [Unique.set,put]

theorem held (h : Ready m s q) :
    Unique.Target (cleared m s q) q := by
  apply h.target.transport
  intro j eq lt
  have ne : s.field.block ≠ j := fun e => h.outside eq (.inr e.symm)
  have bound : j < (Unique.set m s q none).blocks.size := by simpa [Unique.set,put] using lt
  refine (Method.prior bound).trans ?_
  simp [Unique.set,put,ne]

theorem retiring (h : Ready m s q) :
    Ready (adopted (cleared m s q) q) (temp (cleared m s q)) q :=
  current (by rw [cleared_size]; omega) (Method.runtime h.field.runtime) (held h)

def updated (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  Unique.set (Unique.dispose m q) s q none

theorem disposal (h : Ready m s q) :
    Unique.dispose (cleared m s q) q = inside (updated m s q) s := by
  cases q with
  | none => rfl
  | some j =>
    have lt : j < (Unique.set m s (some j) none).blocks.size := by
      simpa [Unique.set,put] using (Unique.Target.bound h.target)
    let ext := (Extension.call dropB.owner s.loc replacement).thenDo .scope
    have disjoint : s.field.block ≠ j := fun e => h.outside rfl (.inr e.symm)
    refine (ext.commute _ _ none lt).trans ?_
    apply congrArg ext.apply
    simp only [Theseus.Framework.overwrite,updated,Unique.set,Unique.dispose,
      Dynamic.released,put,Array.setIfInBounds_comm _ _ disjoint]

private theorem releasePointer (m : Memory) (n : Nat) (x : Addr) :
    let bs := m.blocks.push (some (Method.param (.ptr .int) (.ptr x)))
    Method.release ⟨Object.holes bs n,m.scopes⟩ m.blocks.size = Method.padded m (n+1) := by
  intro bs
  have lt : m.blocks.size < bs.size := by simp [bs]
  have param : (Object.holes bs n)[m.blocks.size]? =
      some (some (Method.param (.ptr .int) (.ptr x))) :=
    (Object.holes_at lt n).trans (by simp [bs])
  rw [Method.release_param (m := ⟨Object.holes bs n,m.scopes⟩) param]
  refine ((Extension.holes n).commute ⟨bs,m.scopes⟩ _ none lt).trans ?_
  have gone : bs.setIfInBounds m.blocks.size none = m.blocks.push none := by
    simp [bs,Array.setIfInBounds,Array.set_push]
  simp only [Extension.holes,Theseus.Framework.overwrite,gone]
  change Method.padded (Method.padded m 1) n = _
  rw [Method.padded_add,Nat.add_comm]

theorem releaseFrame (m : Memory) (s : Unique.Site) (n : Nat) (x := Addr.null) :
    (Method.padded (Method.frame dropB.owner s.loc (.pointer "d3" x) m) n).leave =
      Method.padded m (n+2) := by
  let mid : Memory := ⟨m.blocks.push (some (Method.self dropB.owner s.loc)),m.scopes⟩
  have first := releasePointer mid n x
  dsimp only at first
  rw [show mid.blocks.size = m.blocks.size + 1 from Array.size_push ..] at first
  change Method.release (Method.release
    ⟨Object.holes (mid.blocks.push (some (Method.param (.ptr .int) (.ptr x)))) n,m.scopes⟩
      (m.blocks.size+1)) m.blocks.size = _
  rw [first]
  exact Method.leave_padded_eq (arg := .none) (cls := dropB.owner) (a := s.loc) rfl (n+1)

theorem skipRest (rest : List Stmt) (m : Memory) :
    To p (.live (.jump .ret :: suffix rest k) vs m.enter)
      (.live (.jump .ret :: endCall k) vs m) := by
  have skip : unwind .ret (suffix rest k) = .leave :: .jump .ret :: endCall k := by
    induction rest with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine To.step (u := .live (.leave :: .jump .ret :: endCall k) vs m.enter)
    ?_ rfl (To.leave rfl)
  exact congrArg (fun code => [State.live code vs m.enter]) skip

def result (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  Method.padded (updated m s q) 7

theorem finish (h : Ready m s q) (rest : List Stmt) :
    To p (.live (.jump .ret :: suffix rest k) (.unit :: vs)
        (Method.padded (Unique.dispose (cleared m s q) q) 5))
      (.live k (.unit :: vs) (result m s q)) := by
  rw [disposal h]
  let home := Method.padded (Method.frame dropB.owner s.loc replacement (updated m s q)) 5
  refine (skipRest rest home).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) home) rfl rfl ?_
  have empty : home.actions = [] := by
    have none : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [home,Memory.actions,Method.padded,Method.frame,Method.scope,none]
  refine (To.leave empty).trans ?_
  rw [show home.leave = result m s q from releaseFrame _ _ 5]
  exact Segment.one rfl rfl

theorem returning :
    To p (.live (.exec (.ret none) :: .leave :: k) vs m)
      (.live (.leave :: .jump .ret :: k) (.unit :: vs) m) :=
  To.step rfl rfl (Segment.one rfl rfl)

theorem event (m : Memory) (s : Unique.Site) (q : Unique.Point) :
    (temp (cleared m s q)).loc = ⟨m.blocks.size + 2,0⟩ := by
  simp [temp,Unique.Site.loc,cleared_size]

/-- Shared endpoint for both branches. This is a description of the final
    memory. The execution proof above checks that the null branch writes
    the field before deleting the old target via the local object. -/
def output (m : Memory) (s : Unique.Site) (q r : Unique.Point) (cost : Nat) :=
  Method.padded (Unique.set (Unique.dispose m q) s q r) cost

variable {r : Unique.Point} {cost : Nat}

theorem disposedSlot (h : Ready m s q) :
    Slot (Unique.dispose m q) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
  h.field.transport (Unique.dispose_other _ (fun eq => h.outside eq (.inr rfl)))
    (Unique.dispose_runtime h.field.runtime q)

theorem effect (h : Ready m s q) (r : Unique.Point) (cost : Nat) :
    Unique.Post m (output m s q r cost) cost (· = s.member) q :=
  Unique.after_dispose h.target (fun _ w eq => h.outside eq (.inr w))
    (by
      simpa only [Nat.zero_add,output,Method.padded,Unique.set] using
        (Changes.write (W := (· = s.member)) (disposedSlot h) (Unique.ptr r) rfl).trans
          (Changes.holes _ cost _))

theorem ready (h : Ready m s q) (incoming : Unique.Target m r)
    (apart : ∀ j, q = some j → r ≠ some j) (cost : Nat) :
    Ready (output m s q r cost) s r := by
  have post := effect h r cost
  have cell : Slot (Unique.set (Unique.dispose m q) s q r) s.field
      (s.image r) 0 (.ptr .int) .live (Unique.ptr r) := (disposedSlot h).after (Unique.ptr_shape r)
  have lt := h.bound
  have before := h.before
  refine ⟨h.nz,h.before,?_,cell.transport ?_ cell.runtime,incoming.transport ?_⟩
  · exact (post.other _ (by omega) (Nat.ne_of_lt before)
      (fun eq => h.outside eq (.inl rfl))).trans h.header
  · exact Object.holes_at (Array.getElem?_eq_some_iff.mp cell.present).choose cost
  · intro j eq valid
    subst r
    have disjoint : j ≠ s.member := by
      intro same
      subst j
      obtain ⟨b,alloc,_⟩ := incoming
      cases Option.some.inj (Option.some.inj (h.field.present.symm.trans alloc.present))
      cases alloc.storage
    exact post.other _ valid disjoint (fun old => apart _ old rfl)

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {x : Unique.Holding}

theorem valid {key : Key} {entry : Entry} (h : Ready out s r)
    (mem : (key,entry) ∈ OwnerDestroy.record s r) : Valid out key entry := by
  simp only [OwnerDestroy.record,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := (OwnerDestroy.cell s).header .live) ⟨h.nz,h.header,rfl,rfl,rfl⟩
  · exact .allocation (b := s.image r) ⟨h.field.nz,h.field.present,rfl,rfl,rfl⟩
  · exact .element h.field

/-- Retain the receiver and its updated field, consuming the old optional
    payload. A new payload, if any, stays in the caller's separate frame. -/
theorem exchange (sup : Supports m s (Unique.targetOf x))
    (after : Ready out s r) (post : Unique.Post m out cost (· = s.member) (Unique.targetOf x)) :
    heap γ m ∗ tickets γ (resources s x) ⊢ |==>
      (heap γ out ∗ tickets γ (OwnerDestroy.record s r)) := by
  have cover := sup.covers.append (Unique.payload.covers (h := x) sup.target)
  refine heap.exchange cover ?_ (fun _ _ => valid after) ?_ ?_ after.field.runtime
  · simp [OwnerDestroy.record,ownerKey,cellKey,Unique.Site.field,Nat.ne_of_lt sup.before]
  · intro key mem
    simp only [OwnerDestroy.record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr rfl))
    · exact .inl (.inl (.inr rfl))
  · intro j lt outside
    exact post.other j lt (fun w => outside (.inl (.inr w))) (fun eq => outside (.inr eq))

end

namespace Nested

/-- Destructor entry rechecks the declaration, including the noexcept
    metadata and the exact body. A name or signature alone cannot enter. -/
theorem enter (lookup : dropB.In p 0 1) (h : Ready m s q) (room : m.blocks.size + 1 ≤ 2^31) :
    Segment p (.live (.destroy dropB.call.key (.loc s.loc) :: k) vs m)
      (.live (.exec command :: .leave :: .endCall dropB.call.key .void :: .barrier ::
        .drop :: .destroyMembers (.loc s.loc) :: .barrier :: k) vs (localFrame s (during m s)))
      [.entered ⟨s.loc,0,dropB.call.key⟩] := by
  have entry := OneField.enter (s := OwnerDestroy.cell s) (body := dropB.fn.body)
    (k := k) (vs := vs) (lookup.voidCall rfl rfl) dropB.nonemptyKey h.nz h.header
    h.field.runtime room
  have shape : dropB.fn.body = .seq [.block [command]] := rfl
  rw [shape] at entry
  exact entry.trans (Arguments.seq.trans Arguments.block)

theorem body (h : Ready m s q) :
    Exec p command (localFrame s (during m s)) (localFrame s (dispose (during m s) q)) := by
  have field : Slot (during m s) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (by
      simp [during,OneField.ending,OneField.replace,OwnerDestroy.cell,Unique.Site.field,
        Nat.ne_of_lt h.before]) h.field.runtime
  have live : Unique.Target (localFrame s (during m s)) q :=
    h.retained.transport (fun _ _ lt => Method.prior lt)
  have read : (localFrame s (during m s)).member (.loc s.loc) ptrB.field.id = .ok (.loc s.field) :=
    h.active.inside.member (f := ⟨ptrB.field.id,false,some s.field,0⟩) rfl rfl
  have change : Unique.dispose (localFrame s (during m s)) q =
      localFrame s (dispose (during m s) q) := by
    cases q with
    | none => rfl
    | some j =>
      let ext := (Extension.call dropB.owner s.loc .none).thenDo .scope
      exact ext.commute _ j none (Unique.Target.bound h.retained)
  rw [← change]
  exact Exec.discard (live.delete
    (eval_read (Eval.member (h.active.self trivial) read) (Method.slot field) (Unique.ptr_readable q)))

theorem teardown (h : Ready m s q) :
    To p (.live (.leave :: .endCall dropB.call.key .void :: .barrier :: .drop ::
        .destroyMembers (.loc s.loc) :: .barrier :: k) vs
        (localFrame s (dispose (during m s) q)))
      (.live k vs (finished m s q)) := by
  have root : (after m s q).blocks[s.root]? = some (some ((OwnerDestroy.cell s).header .destroying)) :=
    (after_old (Nat.lt_trans h.before h.bound) (fun eq => h.outside eq (.inl rfl))).trans
      h.active.present
  have field : (after m s q).blocks[s.member]? = some (some (s.image q)) := by
    rw [after_old h.bound (fun eq => h.outside eq (.inr rfl))]
    simp only [during,OneField.ending,OneField.replace,OwnerDestroy.cell,
      Array.getElem?_setIfInBounds_ne (Nat.ne_of_lt h.before)]
    exact h.field.present
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop ::
    .destroyMembers (.loc s.loc) :: .barrier :: k) (.unit :: vs)
    (Method.frame dropB.owner s.loc .none (dispose (during m s) q))) rfl rfl ?_
  refine Method.leave.trans (To.step rfl rfl (To.step rfl rfl ?_))
  exact (OneField.teardown (s := OwnerDestroy.cell s) (t := .ptr .int) (v := Unique.ptr q)
    h.before root field rfl).trans (Segment.one rfl rfl)

end Nested

#print axioms Source.selected
#print axioms Source.Selected.paths
#print axioms enter
#print axioms reserve
#print axioms construct
#print axioms writeField
#print axioms retiring
#print axioms returning
#print axioms queued
#print axioms Nested.enter
#print axioms Nested.body
#print axioms Nested.teardown
#print axioms expired
#print axioms finish
#print axioms effect
#print axioms ready
#print axioms exchange

end OwnerReset
