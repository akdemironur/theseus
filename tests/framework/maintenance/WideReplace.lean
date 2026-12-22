import WideFrame

namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed
open Theseus.Framework (MemberSlot PrivatePointer Extension)
open OwnerDestroy (dropB)

variable {p : Program} {ss : List Stmt} {m : Memory} {s : Site}
  {q : Unique.Point} {i : Info} {j : Nat} {order : List Nat} {k : Code} {stack vs : Stack}

def binding : Param := ⟨"d5",.record cls,false⟩
def temp (m : Memory) : Site := ⟨binding.id,m.blocks.size,0⟩

namespace Source
def info (pos : String) (ty := Ty.ptr .int) (cat := Cat.prvalue) : Info :=
  ⟨ty,cat,"examples/deterministic/b/owner.hpp:" ++ pos⟩
def read (pos id : String) (ty := Ty.ptr .int) :=
  Expr.cast (info pos ty) "LValueToRValue" (.var (info pos ty .lvalue) id)
def null (pos : String) :=
  Expr.cast (info pos) "NullToPointer" (.lit (info pos (.ptr .void)) 0)
def member (pos : String) :=
  Expr.member (info pos (.ptr .int) .lvalue)
    (.unary (info pos (.record cls) .lvalue) "*" false
      (read pos "this" (.ptr (.record cls)))) ptrId
theorem evalNull (pos : String) : Eval p (null pos) m (Unique.ptr none) m :=
  Eval.cast Eval.lit (by decide) rfl
end Source


def replacement := Method.Arg.pointer "d4" .null
abbrev inside (m : Memory) (s : Site) := Method.body cls s.loc replacement m

structure Labels where
  guardAt : String
  nullAt : String
  constructAt : String
  readAt : String
  memberAt : String
  assignAt : String
  zeroAt : String
  initialAt : String

namespace Labels

variable (l : Labels)

def construction := Source.info l.constructAt (.record cls)
def test := Expr.binary (Source.info l.guardAt .bool) "==" (Source.read l.guardAt "d4") (Source.null l.nullAt)
def arg := Expr.cast (Source.info l.readAt) "LValueToRValue" (Source.member l.readAt)
def decl := Stmt.seq [.decl binding (.construct l.construction adopt.key [l.arg])]
def store := Stmt.eval (.binary (Source.info l.memberAt (.ptr .int) .lvalue) "="
  (Source.member l.memberAt) (Source.null l.assignAt))
def branch := Stmt.block [l.decl,l.store,.ret none]
def operation (ss : List Stmt) : Func :=
  ⟨reset.key,[⟨"this",.ptr (.record cls),false⟩,⟨"d4",.ptr .int,false⟩],.void,
    .seq [.block (.branch l.test l.branch .skip :: ss)],true⟩
def create : Func :=
  ⟨adopt.key,[⟨"this",.ptr (.record cls),false⟩,⟨"d0",.ptr .int,false⟩],.void,
    .seq [.fieldInit intField (.lit (Source.info l.zeroAt .int) 0),.fieldInit ptrField (Source.read l.initialAt "d0"),.block []],true⟩
def initCode (m : Memory) (k : Code) : Code :=
  .initLocal l.construction binding (temp m).loc :: k

end Labels

structure Checked (p : Program) (l : Labels) (ss : List Stmt) : Prop where
  lookupReset : p.funcs.find? (·.name == reset.key) = some (l.operation ss)
  lookupCtor : p.funcs.find? (·.name == adopt.key) = some l.create
  schema : p.records.filter (·.name == cls) = [layout]


variable {l : Labels}

namespace Replace
def arg (j : Nat) := Method.Arg.pointer "d4" ⟨j,0⟩
abbrev params (m : Memory) (s : Site) (j : Nat) :=
  Method.frame cls s.loc (arg j) m
abbrev context (m : Memory) (s : Site) (j : Nat) (u : PrivatePointer) :=
  u.memory (params m s j)

theorem distinct (j : Nat) : (arg j).distinct := by change "d4" ≠ "this"; decide

abbrev Member (m : Memory) (s : Site) (q : Unique.Point) :=
  MemberSlot m s.loc s.field cls ptrId (s.header .live)
    (s.image q) 0 (.ptr .int) (Unique.ptr q)

theorem member (h : Ready m s q) : Member m s q :=
  ⟨direct h,⟨⟨ptrId,false,some s.field,8⟩,rfl,rfl⟩,h.field⟩

theorem retained (h : Ready m s q) : Member (Unique.dispose m q) s q := by
  apply (member h).transport _ (Unique.dispose_runtime h.field.runtime q)
  intro n _ own
  exact Unique.dispose_other _ (fun eq => h.outside eq (own.imp_right Or.inl))

def read (pos : String) := Expr.cast (Source.info pos) "LValueToRValue" (Source.member pos)
def delete (i : Info) (e : Expr) := Stmt.eval (.deleteObj i false e)

theorem dropOld (h : Ready m s q) (pos : String) (i : Info) :
    Exec p (delete i (read pos)) (params m s j).enter
      (params (Unique.dispose m q) s j).enter := by
  have live : Unique.Target (params m s j).enter q :=
    h.target.transport (fun _ _ lt => Method.prior lt)
  have freed : Unique.dispose (params m s j).enter q = (params (Unique.dispose m q) s j).enter := by
    cases q with
    | none => rfl
    | some n =>
      let ext := (Extension.call cls s.loc (arg j)).thenDo .scope
      exact ext.commute _ n none (Unique.Target.bound h.target)
  rw [← freed]
  exact Exec.discard (live.delete ((member h).read (localPtr := .none)
    (distinct j) trivial (Unique.ptr_readable q)))

def save (pos : String) := Stmt.seq [.decl ⟨"d6",.ptr .int,false⟩ (read pos)]
def localPtr (q : Unique.Point) := PrivatePointer.saved "d6" .int (Unique.pointAddr q)
abbrev saved (m : Memory) (s : Site) (j : Nat) (q : Unique.Point) :=
  context m s j (localPtr q)

theorem capture (h : Ready m s q) (pos : String) (room : m.blocks.size + 3 ≤ 2^31) :
    Exec p (save pos) (params m s j).enter (saved m s j q) := by
  have cost : (params m s j).blocks.size = m.blocks.size+2 :=
    MemberSlot.frameSize _ _ _ _
  refine PointerLocal.declare (m := params m s j) (by omega) (by omega) ?_
  rw [← Unique.point_ptr]
  have slot : Slot (params m s j) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (Method.prior (arg := arg j) h.bound)
      ((Extension.call cls s.loc (arg j)).runtime _ h.field.runtime)
  exact ((member h).inScope (distinct j) (by decide)).read (PointerLocal.slot _ _ slot)
    (Unique.ptr_readable q)

theorem dropSaved (h : Ready m s q) (pos : String) (i : Info) :
    Exec p (delete i (Source.read pos "d6")) (saved m s j q)
      (saved (Unique.dispose m q) s j q) := by
  have cost : (params m s j).blocks.size = m.blocks.size+2 := MemberSlot.frameSize _ _ _ _
  have rt : (params m s j).constantFloor = none :=
    (Extension.call cls s.loc (arg j)).runtime _ h.field.runtime
  have live : Unique.Target (saved m s j q) q :=
    h.target.transport (fun _ _ lt =>
      (PointerLocal.prior _ _ (by rw [cost]; omega)).trans (Method.prior lt))
  have freed : Unique.dispose (saved m s j q) q = saved (Unique.dispose m q) s j q := by
    cases q with
    | none => rfl
    | some n =>
      have lt := Unique.Target.bound h.target
      let ext := Extension.call cls s.loc (arg j)
      have release : Dynamic.released (params m s j) n =
          params (Dynamic.released m n) s j := ext.commute _ n none lt
      unfold saved context
      rw [Unique.dispose,Unique.dispose,← release]
      have bound : n < (params m s j).blocks.size := by omega
      simp [localPtr,PrivatePointer.memory,Dynamic.released,PointerLocal.place,
        PointerLocal.addr,Array.setIfInBounds,Array.set_push,bound,Nat.lt_succ_of_lt bound]
  rw [← freed]
  apply Exec.discard
  apply live.delete
  rw [Unique.point_ptr]
  exact PointerLocal.read (m := params m s j) (t := .int) (by omega) rt

def keeps : PrivatePointer → Prop
  | .none => True
  | .saved id _ _ => id ≠ "d4"

variable {u : PrivatePointer}

theorem incoming (rt : m.constantFloor = none) (unshadowed : keeps u) (pos : String) :
    Eval p (Source.read pos "d4") (context m s j u) (.ptr ⟨j,0⟩) (context m s j u) := by
  cases u with
  | none => exact Method.pointer rt
  | saved id ty a =>
    let d : Addr := ⟨m.blocks.size + 1,0⟩
    let mem := context m s j (.saved id ty a)
    have free : id ≠ "d4" := unshadowed
    have name : mem.lookup "d4" = .ok (.loc d) := by
      simp [mem,PrivatePointer.memory,PointerLocal.place,params,arg,Method.frame,
        Method.scope,Method.Arg.names,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm free),d]
      rfl
    have slot : Slot (params m s j) d (Method.param (.ptr .int) (.ptr ⟨j,0⟩))
        0 (.ptr .int) .live (.ptr ⟨j,0⟩) :=
      ⟨Nat.succ_ne_zero _,by simp only [params,Method.frame,arg,Method.Arg.attach,d,
        Array.getElem?_push,Array.size_push,↓reduceIte],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
        (Extension.call cls s.loc (arg j)).runtime _ rt⟩
    exact eval_read (Eval.var name) (PointerLocal.slot _ _ slot) (by intro e; cases e)

def assignment (pos rhs : String) := Stmt.eval (.binary (Source.info pos (.ptr .int) .lvalue)
  "=" (Source.member pos) (Source.read rhs "d4"))

theorem assign (h : Ready m s q) (self : u.free) (unshadowed : keeps u) (pos rhs : String) :
    Exec p (assignment pos rhs) (context (Unique.dispose m q) s j u)
      (context (set (Unique.dispose m q) s q (some j)) s j u) :=
  (retained h).write (distinct j) self
    (incoming (Unique.dispose_runtime h.field.runtime q) unshadowed rhs)

theorem returnVoid (n : Nat) :
    To p (.live (endCall k) vs (Method.padded (params m s j) n))
      (.live k (.unit :: vs) (Method.padded m (n+2))) := by
  let home := Method.padded (params m s j) n
  have empty : home.actions = [] := by
    have nil : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [home,Method.padded,Memory.actions,params,Method.frame,Method.scope,nil]
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs) home) rfl rfl ?_
  refine (To.leave empty).trans ?_
  rw [show home.leave = Method.padded m (n+2) from releaseFrame m ⟨s.id,s.root,s.member⟩ n ⟨j,0⟩]
  exact Segment.one rfl rfl

theorem oldExit :
    To p (.live (.leave :: endCall k) vs (params m s j).enter)
      (.live k (.unit :: vs) (Method.padded m 2)) :=
  (To.leave rfl).trans (returnVoid 0)

theorem newExit :
    To p (.live (.leave :: endCall k) vs (saved m s j q))
      (.live k (.unit :: vs) (Method.padded m 3)) :=
  PointerLocal.stable_leave.to.trans (returnVoid 1)


end Replace
namespace Checked

open _root_.OwnerReset.Wide.Replace (params arg)

theorem someTest (l : Labels) (h : Ready m s q) (incoming : Unique.Target m (some j))
    (null : m.blocks[0]? = some none) :
    Eval p l.test (params m s j).enter (boolean false) (params m s j).enter := by
  have lt := Unique.Target.bound incoming
  obtain ⟨_,a,_⟩ := incoming
  have guarded : (params m s j).enter.blocks[0]? = some none :=
    (Method.prior (Nat.zero_lt_of_lt lt)).trans null
  have check := Eval.null_eq (p := p) (i := Source.info l.guardAt .bool) (j := j)
    (l := Source.read l.guardAt "d4") guarded rfl (fun _ _ => rfl)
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

def directTail (del : Info) (operand lhs rhs : String) :=
  [Replace.delete del (Replace.read operand),Replace.assignment lhs rhs]
def savedTail (del : Info) (field operand lhs rhs : String) :=
  [Replace.save field,Replace.delete del (Source.read operand "d6"),Replace.assignment lhs rhs]

def Nonempty (a : Args) (p : Program) (cost : Nat) :=
  ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
    Transfer a p (some (j,n)) cost []

theorem directTailRule {del : Info} {operand lhs rhs : String}
    (src : Checked p l (directTail del operand lhs rhs)) (a : Args) (sup : inputs a) :
    Nonempty a p 2 := by
  intro j n target null γ i order stack vs k args ordinary room
  apply liftReplacement (y := some (j,n)) sup target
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
    (by change "d6" ≠ "this"; decide) (by change "d6" ≠ "d4"; decide)
    lhs rhs _ _).trans Replace.newExit

theorem savedTailRule {del : Info} {field operand lhs rhs : String}
    (src : Checked p l (savedTail del field operand lhs rhs)) (a : Args) (sup : inputs a) :
    Nonempty a p 3 := by
  intro j n target null γ i order stack vs k args ordinary room
  apply liftReplacement (y := some (j,n)) sup target
  intro h
  exact src.savedProgress h target null args ordinary room


#print axioms directTailRule
#print axioms savedTailRule
end Checked
end OwnerReset.Wide
