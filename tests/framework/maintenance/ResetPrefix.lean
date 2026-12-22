import ReuseReset

/-! Re-select reset and the adopting constructor with new source labels.
    The representation, ABI and caller obligations remain those of
    OwnerReset.Replay.Parent. The null prefix establishes the state
    immediately before cleanup, with no assumption about the destructor. -/
namespace OwnerReset.Relocated
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework (Destination Extension Occurrence)
open Theseus.Framework.Revalidate

structure Labels where
  guardAt : String
  nullAt : String
  constructAt : String
  readAt : String
  memberAt : String
  assignAt : String
  initialAt : String

namespace Labels

variable (l : Labels)

def construction := Source.info l.constructAt (.record dropB.owner)
def test := Expr.binary (Source.info l.guardAt .bool) "==" (Source.read l.guardAt "d3") (Source.null l.nullAt)
def arg := Expr.cast (Source.info l.readAt) "LValueToRValue" (Source.member l.readAt)
def decl := Stmt.seq [.decl binding (.construct l.construction adopt.key [l.arg])]
def store := Stmt.eval (.binary (Source.info l.memberAt (.ptr .int) .lvalue) "="
  (Source.member l.memberAt) (Source.null l.assignAt))
def branch := Stmt.block [l.decl,l.store,.ret none]
def operation (ss : List Stmt) : Func :=
  ⟨reset.key,[⟨"this",.ptr (.record dropB.owner),false⟩,⟨"d3",.ptr .int,false⟩],.void,
    .seq [.block (.branch l.test l.branch .skip :: ss)],true⟩
def create : Func :=
  ⟨adopt.key,[⟨"this",.ptr (.record dropB.owner),false⟩,⟨"d0",.ptr .int,false⟩],.void,
    .seq [.fieldInit ptrB.field (Source.read l.initialAt "d0"),.block []],true⟩
def initCode (m : Memory) (k : Code) : Code :=
  .initLocal l.construction binding (temp m).loc :: k

end Labels

structure Checked (p : Program) (l : Labels) (ss : List Stmt) : Prop where
  lookupReset : p.funcs.find? (·.name == reset.key) = some (l.operation ss)
  lookupCtor : p.funcs.find? (·.name == adopt.key) = some l.create
  layout : p.records.filter (·.name == dropB.owner) = [dropB.record]

variable {p : Program} {m : Memory} {s : Unique.Site} {q : Unique.Point} {k : Code} {vs : Stack}
  {i : Info} {j : Nat} {ss : List Stmt} {l : Labels} {stack : Stack} {order : List Nat}

namespace Checked
theorem nullTest (l : Labels) (h : Ready m s q) :
    Eval p l.test (inside m s) (boolean true) (inside m s) := by
  have same : (inside m s).unspecifiedEq .null .null = false := by
    unfold Memory.unspecifiedEq
    cases (inside m s).completeExtent Addr.null.block <;> simp
  exact Eval.pointer_compare (fun _ _ => rfl) (Method.pointer h.field.runtime)
    (Source.evalNull l.nullAt) same same rfl

theorem enterNull (src : Checked p l ss)
    (h : Ready m s q) (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (.exec l.decl :: .exec l.store :: .exec (.ret none) :: .leave ::
        suffix ss k) vs (inside m s).enter) := by
  have this := direct h
  refine (Method.enter_checked (arg := replacement) rfl src.lookupReset (ordinary _ _)
    this.runtime room trivial this.mostDerived (this.checkCall (.inl rfl)) this.recordName
    args).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval l.test ::
    .choose l.test.info [.exec l.branch] [.exec .skip] :: suffix ss k)
      vs (inside m s)) rfl rfl ?_
  exact (nullTest l h _ _).trans (To.step rfl rfl Arguments.block)

theorem allocate (h : Ready m s q) (room : m.blocks.size + 3 ≤ 2^31) :
    To p (.live (.exec l.decl :: k) vs (inside m s).enter)
      (.live (.construct l.construction adopt.key [0] :: l.initCode (inside m s) k)
        (Unique.ptr q :: vs) (reserved (inside m s))) := by
  let mem := inside m s
  have start : mem.enter.reserveLocal binding = .ok (reserved mem,(temp mem).loc) := by
    have limit : ¬2147483648 ≤ mem.blocks.size := by unfold mem; rw [depth]; omega
    simp [Memory.reserveLocal,Memory.reserve,Memory.enter,limit]
    rfl
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.construct l.construction adopt.key [l.arg]) ::
      l.initCode mem k) vs (reserved mem)) ?_ rfl ?_
  · change [startLocal binding (.construct l.construction adopt.key [l.arg]) k vs mem.enter] = _
    simp only [startLocal,start]
    rfl
  obtain ⟨access,field⟩ := (Access.reserved h).read (p := p) h l.readAt
  have read : Eval p l.arg (reserved mem) (Unique.ptr q) (reserved mem) :=
    eval_read access field (Unique.ptr_readable q)
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => exact read _ _
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[(l.arg,0)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact read _ _

theorem initial (src : Checked p l ss) (m : Memory) (q : Unique.Point) :
    (destination m).Constructor p adopt.key (.pointer "d0" (Unique.pointAddr q))
      (Source.read l.initialAt "d0") :=
  ⟨src.lookupCtor,by
      change p.records.find? (·.name == dropB.owner) = some dropB.record
      rw [← List.head?_filter,src.layout]; rfl,
    by change Memory.layout p.records (p.records.length+1) dropB.record.fields = _; rfl,
    rfl,rfl,rfl,by decide,
    by change "d0" ≠ "this"; decide,fun _ _ _ => rfl⟩

theorem construct (src : Checked p l ss) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size + 4 ≤ 2^31) :
    To p (.live (.construct l.construction adopt.key [0] :: l.initCode m k)
        (Unique.ptr q :: vs) (reserved m)) (.live k vs (adopted m q)) := by
  have pending : (destination m).Reserved (reserved m) :=
    ⟨nz,rfl,by simp [reserved,destination]; rfl,rt⟩
  rw [← published,Unique.point_ptr]
  exact Destination.build (.pointer "d0" (Unique.pointAddr q)) (reserved m) (Unique.pointAddr q)
    0 pending (initial src m q) rfl rfl trivial
    (by simp [reserved,Method.Arg.cost]; omega) (.inl rfl) pending
    (Destination.pointerInput pending)

theorem writeField (h : Ready m s q) :
    Exec p l.store (adopted (inside m s) q)
      (adopted (inside (Unique.set m s q none) s) q) := by
  obtain ⟨lhs,field⟩ := (Access.adopted h).read (p := p) h l.memberAt
  have step := eval_assign (i := Source.info l.memberAt (.ptr .int) .lvalue)
    (Source.evalNull l.assignAt) lhs field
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


open Replace (params arg)

theorem someTest (l : Labels) (h : Ready m s q) (incoming : Unique.Target m (some j))
    (null : m.blocks[0]? = some none) :
    Eval p l.test (params m s j).enter (boolean false) (params m s j).enter := by
  have lt := Unique.Target.bound incoming
  obtain ⟨_,a,_⟩ := incoming
  have guarded : (params m s j).enter.blocks[0]? = some none :=
    (Method.prior (Nat.zero_lt_of_lt lt)).trans null
  have check := Eval.null_eq (p := p) (i := Source.info l.guardAt .bool) (j := j)
    (l := Source.read l.guardAt "d3") guarded rfl (fun _ _ => rfl)
    (Method.pointer h.field.runtime) (Source.evalNull l.nullAt)
  rw [beq_eq_false_iff_ne.mpr a.nz] at check
  exact check

/-- The guard reads the current parameter in both argument schedules.
    The continuation here starts at the actual selected replacement tail. -/
theorem enterSome (src : Checked p l ss) (h : Ready m s q)
    (incoming : Unique.Target m (some j)) (null : m.blocks[0]? = some none)
    (args : gather order stack = ([.ptr s.loc,.ptr ⟨j,0⟩],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (suffix ss k) vs (params m s j).enter) := by
  have this := direct h
  refine (Method.enter_checked (arg := arg j) rfl src.lookupReset (ordinary _ _)
    this.runtime room trivial this.mostDerived (this.checkCall (.inl rfl)) this.recordName
    args).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval l.test ::
    .choose l.test.info [.exec l.branch] [.exec .skip] :: suffix ss k)
      vs (params m s j).enter) rfl rfl ?_
  exact (someTest l h incoming null _ _).trans (To.step rfl rfl (Segment.one rfl rfl))

/-- Constructor and store have finished. Whether this local actually
    releases the old target is a question for the selected destructor. -/
theorem pending (src : Checked p l ss) (h : Ready m s q)
    (args : gather order stack = ([.ptr s.loc,.ptr .null],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live (.destroy dropB.call.key (.loc (temp (cleared m s q)).loc) ::
        .expire :: .jump .ret :: suffix ss k) (.unit :: vs) (adopted (cleared m s q) q)) := by
  refine (src.enterNull h args ordinary (by omega)).trans ?_
  refine (allocate (l := l) h (by omega)).trans ?_
  refine (src.construct (by rw [depth]; omega) (Method.runtime h.field.runtime)
    (by rw [depth]; omega)).trans ?_
  exact (writeField (l := l) h _ _).trans (returning.trans (queued (retiring h)))

open Replay (Transfer Args inputs word)

theorem nullArm (src : Checked p l ss) (drop : dropB.In p 0 1) (a : Args) (sup : inputs a) :
    Transfer a p none 7 (word a.m) := by
  intro γ i order stack vs k args ordinary room
  apply Replace.liftReplacement (y := none) sup trivial
  intro h
  let q := Unique.targetOf a.x
  dsimp only [word]
  rw [← event a.m a.s q]
  have later := retiring h
  have spare : (adopted (cleared a.m a.s q) q).blocks.size + 1 ≤ 2^31 := by
    rw [adopted_size,cleared_size]
    omega
  refine (src.pending h args ordinary room).trans ?_
  refine (Nested.enter drop later spare).trans (w := []) ?_
  refine (Nested.body later _ _).trans ((Nested.teardown later).trans ?_)
  exact (expired (held h) later.retired).trans (finish h ss)

def directTail (del : Info) (operand lhs rhs : String) :=
  [Replace.delete del (Replace.read operand),Replace.assignment lhs rhs]
def savedTail (del : Info) (field operand lhs rhs : String) :=
  [Replace.save field,Replace.delete del (Source.read operand "d5"),Replace.assignment lhs rhs]

def Nonempty (a : Args) (p : Program) (cost : Nat) :=
  ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
    Transfer a p (some (j,n)) cost []

theorem directTailRule {del : Info} {operand lhs rhs : String}
    (src : Checked p l (directTail del operand lhs rhs)) (a : Args) (sup : inputs a) :
    Nonempty a p 2 := by
  intro j n target null γ i order stack vs k args ordinary room
  apply Replace.liftReplacement (y := some (j,n)) sup target
  intro h
  refine (src.enterSome h target null args ordinary room).trans ?_
  refine (Replace.dropOld h operand del _ _).trans ?_
  exact (Replace.assign (u := .none) h trivial trivial lhs rhs _ _).trans Replace.oldExit

theorem savedProgress {del : Info} {field operand lhs rhs : String}
    (src : Checked p l (savedTail del field operand lhs rhs))
    (h : Ready m s q) (target : Unique.Target m (some j)) (null : m.blocks[0]? = some none)
    (args : gather order stack = ([.ptr s.loc,.ptr ⟨j,0⟩],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 3 ≤ 2^31) :
    To p (.live (.invoke i reset.key order :: k) stack m)
      (.live k (.unit :: vs) (output m s q (some j) 3)) := by
  refine (src.enterSome h target null args ordinary (by omega)).trans ?_
  refine (Replace.capture h field room _ _).trans ?_
  refine (Replace.dropSaved h operand del _ _).trans ?_
  exact (Replace.assign (u := Replace.localPtr q) h
    (by change "d5" ≠ "this"; decide) (by change "d5" ≠ "d3"; decide)
    lhs rhs _ _).trans Replace.newExit

theorem savedTailRule {del : Info} {field operand lhs rhs : String}
    (src : Checked p l (savedTail del field operand lhs rhs)) (a : Args) (sup : inputs a) :
    Nonempty a p 3 := by
  intro j n target null γ i order stack vs k args ordinary room
  apply Replace.liftReplacement (y := some (j,n)) sup target
  intro h
  exact src.savedProgress h target null args ordinary room

end Checked

/-- Only source labels are projected. Checked requires the whole method and
    constructor shapes independently of the descendant that proves a rule. -/
def atInfo (f : Func) (path : List Nat) : Info :=
  match (Occurrence.Node.stmt f.body).atPath path with
  | some (.expr e) => e.info
  | _ => ⟨.void,.prvalue,""⟩

def label (f : Func) (path : List Nat) : String :=
  ((atInfo f path).atLoc.drop "examples/deterministic/b/owner.hpp:".length).toString

def labels (op ctor : Func) : Labels :=
  ⟨label op [0,0,0],label op [0,0,0,1],label op [0,0,1,0,0,0],
   label op [0,0,1,0,0,0,0],label op [0,0,1,1,0],label op [0,0,1,1,0,1],label ctor [0,0]⟩

def directSuffix (op : Func) :=
  Checked.directTail (atInfo op [0,1,0]) (label op [0,1,0,0])
    (label op [0,2,0]) (label op [0,2,0,1])

def savedSuffix (op : Func) :=
  Checked.savedTail (atInfo op [0,2,0]) (label op [0,1,0,0]) (label op [0,2,0,0])
    (label op [0,3,0]) (label op [0,3,0,1])

/-- At unchanged null sites the same original checked law can be used.
    The live selection and the recovered destructor lookup remain separate. -/
theorem checkedOrigin (a : Replay.Args) :
    Plan.Checked Replay.law (Replay.world a Pair.b) (Replay.prior a) := by
  refine ⟨Replay.fixed _ _,rfl,rfl,rfl,rfl,⟨trivial,rfl,trivial,rfl,rfl,rfl⟩,?_⟩
  intro facts
  refine Replay.Retained.mk rfl rfl ?_
  intro p ss src layout pos lookup
  have path : Checked p (labels reset.fn adopt.fn) ss :=
    ⟨src.lookupReset,src.lookupCtor,src.layout⟩
  exact path.nullArm ⟨src.layout,layout,pos,lookup⟩ a facts

#print axioms Checked.pending
#print axioms Checked.nullArm
#print axioms Checked.directTailRule
#print axioms Checked.savedTailRule
#print axioms checkedOrigin
end OwnerReset.Relocated
