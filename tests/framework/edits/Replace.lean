import Reset
import Theseus.Library.PointerLocal

/-! Non-null sibling of OwnerCell::reset. A caller must instantiate the
    statement tail from the current selected definition. Reading the old
    value directly and reading it through a saved pointer are distinct
    source steps with different frame charges. -/
namespace OwnerReset.Replace
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library OwnerDestroy
open Theseus.Framework (MemberSlot PrivatePointer Extension)

variable {p : Program} {ss : List Stmt} {m : Memory} {s : Unique.Site}
  {q : Unique.Point} {i : Info} {j : Nat} {order : List Nat} {k : Code} {stack vs : Stack}

def arg (j : Nat) := Method.Arg.pointer "d3" ⟨j,0⟩
abbrev params (m : Memory) (s : Unique.Site) (j : Nat) :=
  Method.frame dropB.owner s.loc (arg j) m
abbrev context (m : Memory) (s : Unique.Site) (j : Nat) (u : PrivatePointer) :=
  u.memory (params m s j)

theorem distinct (j : Nat) : (arg j).distinct := by change "d3" ≠ "this"; decide

theorem test (h : Ready m s q) (incoming : Unique.Target m (some j))
    (null : m.blocks[0]? = some none) :
    Eval p Source.guard (params m s j).enter (boolean false) (params m s j).enter := by
  have lt := Unique.Target.bound incoming
  obtain ⟨_,a,_⟩ := incoming
  have guarded : (params m s j).enter.blocks[0]? = some none :=
    (Method.prior (Nat.zero_lt_of_lt lt)).trans null
  have check := Eval.null_eq (p := p) (i := Source.info "25:9" .bool) (j := j)
    (l := Source.read "25:9" "d3") guarded rfl (fun _ _ => rfl)
    (Method.pointer h.field.runtime) (Source.evalNull "25:24")
  rw [beq_eq_false_iff_ne.mpr a.nz] at check
  exact check

/-- The guard reads the current parameter in both argument schedules.
    The continuation here starts at the actual selected replacement tail. -/
theorem enter (src : Source.Selected p ss) (h : Ready m s q)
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
  refine To.step (u := .live (.eval Source.guard ::
    .choose Source.guard.info [.exec Source.branch] [.exec .skip] :: suffix ss k)
      vs (params m s j).enter) rfl rfl ?_
  exact (test h incoming null _ _).trans (To.step rfl rfl (Segment.one rfl rfl))

abbrev Member (m : Memory) (s : Unique.Site) (q : Unique.Point) :=
  MemberSlot m s.loc s.field dropB.owner ptrB.field.id ((OwnerDestroy.cell s).header .live)
    (s.image q) 0 (.ptr .int) (Unique.ptr q)

theorem member (h : Ready m s q) : Member m s q :=
  ⟨direct h,⟨⟨ptrB.field.id,false,some s.field,0⟩,rfl,rfl⟩,h.field⟩

theorem retained (h : Ready m s q) : Member (Unique.dispose m q) s q := by
  apply (member h).transport _ (Unique.dispose_runtime h.field.runtime q)
  intro n _ own
  exact Unique.dispose_other _ (fun eq => h.outside eq own)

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
      let ext := (Extension.call dropB.owner s.loc (arg j)).thenDo .scope
      exact ext.commute _ n none (Unique.Target.bound h.target)
  rw [← freed]
  exact Exec.discard (live.delete ((member h).read (localPtr := .none)
    (distinct j) trivial (Unique.ptr_readable q)))

def save (pos : String) := Stmt.seq [.decl ⟨"d5",.ptr .int,false⟩ (read pos)]
def localPtr (q : Unique.Point) := PrivatePointer.saved "d5" .int (Unique.pointAddr q)
abbrev saved (m : Memory) (s : Unique.Site) (j : Nat) (q : Unique.Point) :=
  context m s j (localPtr q)

theorem capture (h : Ready m s q) (pos : String) (room : m.blocks.size + 3 ≤ 2^31) :
    Exec p (save pos) (params m s j).enter (saved m s j q) := by
  have cost : (params m s j).blocks.size = m.blocks.size+2 :=
    MemberSlot.frameSize _ _ _ _
  refine PointerLocal.declare (m := params m s j) (by omega) (by omega) ?_
  rw [← Unique.point_ptr]
  have slot : Slot (params m s j) s.field (s.image q) 0 (.ptr .int) .live (Unique.ptr q) :=
    h.field.transport (Method.prior (arg := arg j) h.bound)
      ((Extension.call dropB.owner s.loc (arg j)).runtime _ h.field.runtime)
  exact ((member h).inScope (distinct j) (by decide)).read (PointerLocal.slot _ _ slot)
    (Unique.ptr_readable q)

theorem dropSaved (h : Ready m s q) (pos : String) (i : Info) :
    Exec p (delete i (Source.read pos "d5")) (saved m s j q)
      (saved (Unique.dispose m q) s j q) := by
  have cost : (params m s j).blocks.size = m.blocks.size+2 := MemberSlot.frameSize _ _ _ _
  have rt : (params m s j).constantFloor = none :=
    (Extension.call dropB.owner s.loc (arg j)).runtime _ h.field.runtime
  have live : Unique.Target (saved m s j q) q :=
    h.target.transport (fun _ _ lt =>
      (PointerLocal.prior _ _ (by rw [cost]; omega)).trans (Method.prior lt))
  have freed : Unique.dispose (saved m s j q) q = saved (Unique.dispose m q) s j q := by
    cases q with
    | none => rfl
    | some n =>
      have lt := Unique.Target.bound h.target
      let ext := Extension.call dropB.owner s.loc (arg j)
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
  | .saved id _ _ => id ≠ "d3"

variable {u : PrivatePointer}

theorem incoming (rt : m.constantFloor = none) (unshadowed : keeps u) (pos : String) :
    Eval p (Source.read pos "d3") (context m s j u) (.ptr ⟨j,0⟩) (context m s j u) := by
  cases u with
  | none => exact Method.pointer rt
  | saved id ty a =>
    let d : Addr := ⟨m.blocks.size + 1,0⟩
    let mem := context m s j (.saved id ty a)
    have free : id ≠ "d3" := unshadowed
    have name : mem.lookup "d3" = .ok (.loc d) := by
      simp [mem,PrivatePointer.memory,PointerLocal.place,params,arg,Method.frame,
        Method.scope,Method.Arg.names,Memory.lookup,List.findSome?,List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm free),d]
      rfl
    have slot : Slot (params m s j) d (Method.param (.ptr .int) (.ptr ⟨j,0⟩))
        0 (.ptr .int) .live (.ptr ⟨j,0⟩) :=
      ⟨Nat.succ_ne_zero _,by simp only [params,Method.frame,arg,Method.Arg.attach,d,
        Array.getElem?_push,Array.size_push,↓reduceIte],Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,
        (Extension.call dropB.owner s.loc (arg j)).runtime _ rt⟩
    exact eval_read (Eval.var name) (PointerLocal.slot _ _ slot) (by intro e; cases e)

def assignment (pos rhs : String) := Stmt.eval (.binary (Source.info pos (.ptr .int) .lvalue)
  "=" (Source.member pos) (Source.read rhs "d3"))

theorem assign (h : Ready m s q) (self : u.free) (unshadowed : keeps u) (pos rhs : String) :
    Exec p (assignment pos rhs) (context (Unique.dispose m q) s j u)
      (context (Unique.set (Unique.dispose m q) s q (some j)) s j u) :=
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
  rw [show home.leave = Method.padded m (n+2) from releaseFrame m s n ⟨j,0⟩]
  exact Segment.one rfl rfl

theorem oldExit :
    To p (.live (.leave :: endCall k) vs (params m s j).enter)
      (.live k (.unit :: vs) (Method.padded m 2)) :=
  (To.leave rfl).trans (returnVoid 0)

theorem newExit :
    To p (.live (.leave :: endCall k) vs (saved m s j q))
      (.live k (.unit :: vs) (Method.padded m 3)) :=
  PointerLocal.stable_leave.to.trans (returnVoid 1)

/-- Match the freshly selected suffix before applying the local rules.
    All expression metadata, parameters and operator spelling participate
    in the equality. The deleted operand is a field in the old body. -/
theorem old (src : Source.Selected p ss) (info : Info) (operand lhs rhs : String)
    (shape : Source.remaining src.operation.fn =
      [delete info (read operand),assignment lhs rhs]) :
    suffix ss k = .exec (delete info (read operand)) ::
      .exec (assignment lhs rhs) :: .leave :: endCall k := by
  rw [src.form] at shape
  change ss = _ at shape
  rw [shape]
  rfl

theorem revised (src : Source.Selected p ss) (info : Info) (field operand lhs rhs : String)
    (shape : Source.remaining src.operation.fn =
      [save field,delete info (Source.read operand "d5"),assignment lhs rhs]) :
    suffix ss k = .exec (save field) :: .exec (delete info (Source.read operand "d5")) ::
      .exec (assignment lhs rhs) :: .leave :: endCall k := by
  rw [src.form] at shape
  change ss = _ at shape
  rw [shape]
  rfl

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

variable {x y : Unique.Holding} {cost : Nat} {word : Word} {γ : GName}

/-- Obtain distinctness from the separate allocation permissions. -/
theorem separate :
    tickets γ (resources s x) ∗ Unique.asset γ y ⊢ ⌜Unique.Apart x y⌝ := by
  unfold resources
  iintro ⟨R,Y⟩
  ihave ⟨-,A⟩ := (tickets.append _ _).1 $$ R
  ihave X := Unique.payload.asset.1 $$ A
  iapply Unique.asset.apart $$ [$X $Y]

/-- Common endpoint for either path at its own charge and observation.
    The path starts only after agreeing the stored pointer with its ticket.
    The incoming asset becomes part of the returned owner. -/
theorem liftReplacement (sup : Supports m s (Unique.targetOf x))
    (target : Unique.Target m (Unique.targetOf y))
    (path : Ready m s (Unique.targetOf x) →
      Segment p (.live (.invoke i reset.key order :: k) stack m)
        (.live k (.unit :: vs) (output m s (Unique.targetOf x) (Unique.targetOf y) cost)) word) :
    Indexed.Rule γ p (.live (.invoke i reset.key order :: k) stack m)
      m iprop(tickets γ (resources s x) ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = word ∧
        Ready out s (Unique.targetOf y) ∧ Unique.Post m out cost (· = s.member) (Unique.targetOf x)⌝ ∗
        tickets γ (resources s y))) := by
  have read : heap γ m ∗ (tickets γ (resources s x) ∗ Unique.asset γ y) ⊢
      ⌜Ready m s (Unique.targetOf x) ∧ Unique.Apart x y⌝ := by
    iintro ⟨W,R,Y⟩
    ihave %h := sup.read $$ [$W $R]
    ihave %ne := separate $$ [$R $Y]
    ipureintro
    exact ⟨h,ne⟩
  apply Rule.inspect read
  rintro ⟨h,ne⟩
  have post := effect h (Unique.targetOf y) cost
  have after := ready h target ne cost
  refine Rule.lift (out := output m s (Unique.targetOf x) (Unique.targetOf y) cost)
    (exit := .value .unit) (path h) ?_
  iintro ⟨W,R,Y⟩
  imod exchange sup after post $$ [$W $R] with ⟨W,T⟩
  ihave Z := Unique.payload.asset.2 $$ Y
  imodintro
  iframe W
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,after,post⟩
  · unfold resources
    iapply (tickets.append _ _).2 $$ [$T $Z]

end

#print axioms separate
#print axioms liftReplacement
#print axioms enter
#print axioms old
#print axioms revised
#print axioms dropOld
#print axioms capture
#print axioms dropSaved
#print axioms incoming
#print axioms assign
#print axioms oldExit
#print axioms newExit

end OwnerReset.Replace
