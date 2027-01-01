import M16Commit

/-! A scalar automatic with a stable initializer expression. Its name is
already in scope during evaluation, though its lifetime has yet to start. -/
namespace Theseus.Logic.Indexed.Automatic.Site

variable {s : Site} {e : Expr} {p : Program} {z y : Int} {b : Block}
  {i j : Info}

theorem initInt (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (value : Eval p e (s.install s.reservedInt) (.num z) (s.install s.reservedInt))
    (plain : ∀ i a, e ≠ .cleanup i a) :
    Exec p (.seq [.decl ⟨s.id,.int,false⟩ e]) s.before (s.install (s.liveInt z)) := by
  intro k vs
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval e :: .initLocal e.info ⟨s.id,.int,false⟩ s.addr :: k)
    vs (s.install s.reservedInt)) ?_ rfl ?_
  · have small : ¬2147483648 ≤ s.blocks.size := Nat.not_le_of_lt room
    change [startLocal ⟨s.id,.int,false⟩ e k vs s.before] = _
    cases e <;> first | exact (plain _ _ rfl).elim |
      (simp [startLocal,arrayType,Memory.reserveLocal,Memory.reserve,before,small]; rfl)
  · refine (value _ _).trans (Arguments.initInt ?_)
    simp [Memory.initScalar, Memory.element, Memory.storageAt, addr, nz, reservedInt,
      Bind.bind, Except.bind, Pure.pure, Except.pure, install, liveInt,
      Array.setIfInBounds, Array.set_push]

theorem name (s : Site) (b : Block) : (s.install b).lookup s.id = .ok (.loc s.addr) := by
  simp [install,Memory.lookup,List.lookup]
  rfl

theorem intSlot (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    Slot (s.install (s.liveInt z)) s.addr (s.liveInt z) 0 .int .live (.num z) :=
  ⟨nz,s.present _,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime⟩

theorem readInt (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j s.id)) (s.install (s.liveInt z))
      (.num z) (s.install (s.liveInt z)) :=
  eval_read (Eval.var (s.name _)) (intSlot nz runtime) (by intro eq; cases eq)

theorem writeInt (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
    (rhs : Eval p e (s.install (s.liveInt z)).enter (.num y) (s.install (s.liveInt z)).enter) :
    Exec p (.block [.eval (.binary i "=" (.var j s.id) e)])
      (s.install (s.liveInt z)) (s.install (s.liveInt y)) := by
  let mem := s.install (s.liveInt z)
  have slot : Slot mem.enter s.addr (s.liveInt z) 0 .int .live (.num z) :=
    (intSlot nz runtime).transport rfl runtime
  have look : mem.enter.lookup s.id = .ok (.loc s.addr) := s.name (s.liveInt z)
  have same : put mem.enter s.addr (s.liveInt z) (.num y) = (s.install (s.liveInt y)).enter := by
    simp [put,mem,install,addr,Array.setIfInBounds,Array.set_push,Memory.enter,liveInt,reservedInt]
    rfl
  have write := eval_assign (i := i) rhs (Eval.var (i := j) look) slot
  rw [same] at write
  intro k vs
  exact Arguments.block.trans ((Exec.discard write _ _).trans (To.leave rfl))

end Theseus.Logic.Indexed.Automatic.Site

namespace Theseus.Library.Mini.Source

def countTest (pos op id : String) (rhs : Expr) :=
  Expr.binary (info pos .bool) op (readVar pos id) rhs

end Theseus.Library.Mini.Source

/-! Decompose the linked push_back definition at the two capacity
checks, the local capacity declaration, and the nested calls. -/
namespace Theseus.Library.Mini.Source

def pushArg (pos : String) := variableAt pos "d17" trackedTy
def pushPlan := read "109:9" (.ptr planTy)
  (.member (info "109:9" (.ptr planTy) .lvalue) (pushArg "109:9") "field:Tracked/plan")
def pushMismatch := Expr.binary (info "109:9" .bool) "!=" pushPlan (load "109:19" plan)
def pushThrow (pos lit : String) (n : Int) :=
  Stmt.block [.eval (.raise (info pos .void) (some (.lit (info lit) n)))]
def pushCheck := Stmt.branch pushMismatch (pushThrow "109:25" "109:31" 74) .skip
def pushSpace := Expr.binary (info "110:9" .bool) "<" (load "110:9" count) (load "110:13" capacity)
def pushAppend := Expr.call (info "111:7" .void) appendName
  [addr "111:7" ty (self "111:7"),pushArg "111:14"]
def pushFast := Stmt.branch pushSpace (.block [.eval pushAppend,.ret none]) .skip
def pushLimit := Expr.binary (info "114:9" .bool) "==" (load "114:9" count) (.lit (info "114:14") limit)
def pushLength := Stmt.branch pushLimit (pushThrow "114:23" "114:29" 73) .skip
def pushDouble := Expr.binary (info "115:16") "*" (.lit (info "115:16") 2) (load "115:20" count)
def pushNext := Stmt.seq [.decl ⟨"d18",.int,false⟩ pushDouble]
def pushAdjust (pos op lit assign rhs : String) (a b : Int) :=
  Stmt.branch (countTest pos op "d18" (.lit (info lit) a))
    (.block [.eval (.binary (info assign .int .lvalue) "=" (variableAt assign "d18" .int)
      (.lit (info rhs) b))]) .skip
def pushOne := pushAdjust "116:9" "==" "116:17" "116:20" "116:27" 0 1
def pushClamp := pushAdjust "117:9" ">" "117:16" "117:25" "117:32" limit limit
def pushCall := Expr.call (info "118:5" .void) growName
  [addr "118:5" ty (self "118:5"),readVar "118:19" "d18",addr "118:25" trackedTy (pushArg "118:26")]
def pushGrowth := [pushNext,pushOne,pushClamp,.eval pushCall]
def pushSlow := pushLength :: pushGrowth
def pushBody := pushCheck :: pushFast :: pushSlow
def push : Func := ⟨pushName,[receiver ty,⟨"d17",trackedTy,true⟩],.void,.seq [.block pushBody],false⟩

theorem push_def {p : Program} (link : p = App.program) :
    p.funcs.find? (·.name == pushName) = some push := by subst p; rfl

end Theseus.Library.Mini.Source

namespace Theseus.Library.Mini.Push
def next (q : State) := grow q.size
end Theseus.Library.Mini.Push

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
variable {m : Memory} {s : Site} {q : State} {arg : Method.Arg}
  {p : Program} {i : Nat} {x : Item} {fn : String} {v : Value}

variable (link : p = App.program)
include link

theorem access (h : Ready m s q) (borrow : q.Borrow i x) :
    Method.Observation p m s.loc atName (.val "d16" i) (.loc x.loc) := by
  refine Method.observe (result := trackedTy) (e := Source.atResult)
    h.layout.vector.direct (.inl rfl) trivial rfl (Source.access_def link) ?_
  let arg := Method.Arg.val "d16" i
  have inside := h.vector.inside (arg := arg) (by change "d16" ≠ "this"; decide)
  have body := h.body (arg := arg)
  exact body.table.at_result borrow (inside.loadData _) (Method.val h.runtime)
    (body.items _ borrow.mem).layout.direct.designate

end Theseus.Library.Mini

namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s : Site} {q : State} {n : Int}
  {e : Expr} {yes : Stmt} {k : Code} {vs : Stack}

theorem no_branch (test : Eval p e m (boolean false) m) : Exec p (.branch e yes .skip) m m := by
  intro rest values
  refine To.step (u := .live (.eval e :: .choose e.info [.exec yes] [.exec .skip] :: rest)
    values m) rfl rfl ?_
  exact (test _ _).trans ((To.choose (b := false) rfl).trans (Exec.skip _ _))


theorem int_literal (pos : String) (h : Fits n) :
    Eval p (.lit (Source.info pos) n) m (.num n) m := by
  have converted : literal (Source.info pos) n = .num n := by
    change convert .int n = _
    have arithmetic := arithmetic_int h
    simp [Theseus.arithmetic] at arithmetic
    split at arithmetic <;> simp_all
  rw [← converted]
  exact Eval.lit

end Theseus.Library.Mini

/-! Enter the public method, compare plans by object identity, and
choose between the append and growth branches. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed

def arg (x : Item) := Method.Arg.record "d17" trackedCls x.loc
abbrev body (m : Memory) (s : Site) (x : Item) := localMem s (arg x) m
def tail (k : Code) : Code := .leave :: .endCall pushName .void :: k
def slow (k : Code) := Source.pushSlow.map Instr.exec ++ tail k
def fast (k : Code) := Instr.drop :: .exec (.ret none) :: .leave :: slow k

variable {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {r : Plan}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

theorem size : (body m s x).blocks.size = m.blocks.size+1 := by
  simp [body,localMem,Method.frame,Method.Arg.attach,arg,Memory.enter]

theorem inside (h : Ready m s q) : Inside (body m s x) s q :=
  h.vector.inside (arg := arg x) (by change "d17" ≠ "this"; decide)

theorem source (borrow : Tracked.Members m r x) (s : Site) : Tracked.Members (body m s x) r x :=
  borrow.transport (fun _ _ lt => Method.prior lt) (Method.runtime borrow.plan.runtime)

theorem plan_root (live : PlanLayout m r) (s : Site) (x : Item) :
    Root (body m s x) r.root planTy :=
  ⟨_,(Method.prior (Array.getElem?_eq_some_iff.mp live.direct.present).choose).trans live.direct.present,
    rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem check (link : p = App.program) (h : Ready m s q)
    (borrow : Tracked.Members m r x) (plan : PlanLayout m r)
    (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if r.root != q.plan.root then Source.pushThrow "109:25" "109:31" 74 else .skip) ::
        .exec Source.pushFast :: slow k) vs (body m s x)) := by
  have d := h.layout.vector.direct
  obtain ⟨_,root,_⟩ := borrow.root
  refine (Method.enter (arg := arg x) (code := Source.push.body) (cls := cls) (result := .void)
    rfl (Source.push_def link) ordinary h.runtime room ⟨_,root.element⟩
    d.mostDerived (d.checkCall (.inl rfl)) d.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  have test : Eval p Source.pushMismatch (body m s x) (boolean (r.root != q.plan.root)) (body m s x) :=
    (plan_root plan s x).eval_ne (plan_root h.layout.plan s x) rfl (fun _ _ => rfl)
      ((source borrow s).read_plan (id := "d17") (s := "109:9") rfl)
      ((inside h).loadPlan "109:19")
  exact select test

theorem enter (link : p = App.program) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if decide ((q.size : Int) < q.cap) then
        Stmt.block [.eval Source.pushAppend,.ret none] else .skip) :: slow k) vs (body m s x)) := by
  have start := check (i := i) link h borrow h.layout.plan hd ordinary room
  rw [bne_self_eq_false] at start
  have here := inside (x := x) h
  have test : Eval p Source.pushSpace (body m s x) (boolean ((q.size : Int) < q.cap)) (body m s x) :=
    Eval.binary (x := q.size) (y := q.cap) (here.loadCount _) (here.loadCapacity _) rfl rfl rfl rfl
  exact start.trans ((Exec.skip _ _).trans (select test))

theorem full (link : p = App.program) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31) (no : ¬q.size < q.cap) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.exec (if (q.size : Int) == limit then Source.pushThrow "114:23" "114:29" 73 else .skip) ::
        (Source.pushGrowth.map Instr.exec ++ tail k)) vs (body m s x)) := by
  have start := enter (i := i) link h borrow hd ordinary room
  rw [decide_eq_false (show ¬(q.size : Int) < q.cap by omega)] at start
  have test : Eval p Source.pushLimit (body m s x) (boolean ((q.size : Int) == limit)) (body m s x) :=
    Eval.binary (x := q.size) (y := limit) ((inside h).loadCount _)
      (int_literal _ (by unfold Fits limit; decide)) rfl rfl rfl rfl
  exact start.trans ((Exec.skip _ _).trans (select test))

end Theseus.Library.Mini.Push

/-! Public reserve and full-capacity push both add two private blocks
before calling copy_and_grow. One has a value parameter and the other
a local capacity. The footprint proof needs only their positions. -/
namespace Theseus.Library.Mini.Wrapper
open Logic Logic.Indexed

structure Frame (m inner : Memory) : Prop where
  size : inner.blocks.size = m.blocks.size + 2
  prior : ∀ j, Kept m inner j
  runtime : inner.constantFloor = none

def close (m out : Memory) : Memory :=
  ⟨(out.blocks.setIfInBounds (m.blocks.size+1) none).setIfInBounds m.blocks.size none,m.scopes⟩

structure Intact (m inner out : Memory) : Prop where
  scopes : out.scopes = inner.scopes
  kept : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+2 → out.blocks[j]? = inner.blocks[j]?

variable {m inner out : Memory} {s : Site} {q v : State} {b : Budget}
  {j d : Nat} {W A : Nat → Prop} {code : Int}

@[simp] theorem close_size : (close m out).blocks.size = out.blocks.size := by simp [close]

theorem close_other (free : j < m.blocks.size ∨ m.blocks.size+2 ≤ j) :
    (close m out).blocks[j]? = out.blocks[j]? := by
  simp (disch := omega) [close,Array.getElem?_setIfInBounds_ne]

theorem close_dead (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+2)
    (lt : j < out.blocks.size) : (close m out).blocks[j]? = some none := by
  rcases show j = m.blocks.size ∨ j = m.blocks.size+1 by omega with eq|eq
  all_goals
    subst j
    simp only [close,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,ite_true]
    repeat' first | rfl | omega | split

theorem close_preserves (dead : out.blocks[j]? = some none) :
    (close m out).blocks[j]? = some none := by
  rcases Nat.lt_or_ge j m.blocks.size with lt|lo
  · exact (close_other (.inl lt)).trans dead
  rcases Nat.lt_or_ge j (m.blocks.size+2) with hi|ge
  · exact close_dead lo hi (Array.getElem?_eq_some_iff.mp dead).choose
  · exact (close_other (.inr ge)).trans dead

theorem Frame.intact (f : Frame m inner) (step : Added inner out d W A)
    (contained : ∀ j, W j → j < m.blocks.size) : Intact m inner out :=
  ⟨step.scopes, fun j lo hi => step.same _ (f.size.symm ▸ hi)
    (fun hit => Nat.not_lt_of_ge lo (contained j hit))⟩

theorem Frame.added (f : Frame m inner) (step : Added inner out d W A) :
    Added m (close m out) (2+d) W A := by
  have size := f.size
  refine ⟨rfl,by rw [close_size,step.size,size,Nat.add_assoc],?_,?_,?_⟩
  · intro j dead
    exact close_preserves (step.dead _ ((f.prior j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead))
  · intro j lt no
    exact (close_other (.inl lt)).trans ((step.same j (by omega) no).trans (f.prior _ lt))
  · intro j lo hi no
    rw [close_size] at hi
    rcases Nat.lt_or_ge j (m.blocks.size+2) with lt|ge
    · exact close_dead lo lt hi
    · exact close_preserves (step.holes _ (by omega) hi no)

theorem close_plan (h : Ready m s q)
    (charge : PlanAt out q.plan b) : PlanAt (close m out) q.plan b :=
  charge.transport (fun _ owned _ => close_other (.inl (h.present (.inr owned)))) h.runtime

theorem Frame.rollback (f : Frame m inner) (h : Ready m s q)
    (step : Grow.RolledBack inner out q.plan d j code)
    (old : Ready out s q) : Intact m inner out ∧
    Grow.RolledBack m (close m out) q.plan (2+d) j code ∧ Ready (close m out) s q := by
  have ge := step.fresh
  rw [f.size] at ge
  exact ⟨f.intact step.effect (fun _ hit => h.present (.inr hit)),
    ⟨f.added step.effect,by omega,(close_other (.inr ge)).trans step.error⟩,
    old.transport (fun _ owned _ => close_other (.inl (h.present owned))) h.runtime⟩

theorem Frame.success (f : Frame m inner) (h : Ready m s q)
    (step : Grow.Completed inner out s q v d)
    (next : Ready out s v) : Intact m inner out ∧
    Grow.Completed m (close m out) s q v (2+d) ∧ Ready (close m out) s v := by
  have fresh (j : Nat) (dyn : v.dynamic j) : m.blocks.size+2 ≤ j := f.size ▸ step.fresh j dyn
  have current : Ready (close m out) s v := by
    refine next.transport (fun j owned _ => close_other ?_) h.runtime
    rcases owned with (obj|dyn)|pl
    · exact .inl (h.present (.inl (.inl obj)))
    · exact .inr (fresh _ dyn)
    · exact .inl (h.present (.inr (step.shared ▸ pl)))
  have effect := f.added step.effect
  exact ⟨f.intact step.effect (fun _ hit => h.present hit),
    ⟨effect,fun j dyn => Nat.le_trans (by omega) (fresh j dyn),
      Grow.Completed.exact h current step.shared effect.same
        (fun j dyn => close_preserves ((step.expired j).mpr dyn).2),step.shared⟩,current⟩

end Theseus.Library.Mini.Wrapper

/-! A single invocation of three stable operands suffices for all
six permitted evaluation orders, including when the body unwinds. -/
namespace Theseus.Logic

theorem Segment.call3 {p : Program} {i : Info} {fn : String} {m : Memory}
    {k : Code} {vs : Stack} {stop : State} {word : List RollbackTrace.Event}
    {a b c : Expr} {x y z : Value}
    (run : Segment p (.live (.invoke i fn [0,1,2] :: k) (z :: y :: x :: vs) m) stop word)
    (step : .live (.invoke i fn [0,1,2] :: k) (z :: y :: x :: vs) m ≠ stop)
    (first : Eval p a m x m) (second : Eval p b m y m) (third : Eval p c m z m) :
    Segment p (.live (.eval (.call i fn [a,b,c]) :: k) vs m) stop word := by
  have post (order stack) (hd : gather order stack = ([x,y,z],vs)) :
      Segment p (.live (.invoke i fn order :: k) stack m) stop word := run.reorder step hd
  have all : ∀ xs, xs.Perm [a,b,c].zipIdx →
      Segment p (.live (callCode i fn xs ++ k) vs m) stop word := by
    intro xs perm
    obtain ⟨_,path,hd⟩ := Arguments.stableThree (i := i) (fn := fn) (k := k) (vs := vs)
      first second third perm
    exact path.trans (post _ _ hd)
  apply Segment.next (w := []) (v := word) (fun _ _ => rfl)
  intro u h
  cases h with
  | call => exact all _ (.refl _)
  | callOrder _ perm => exact all _ perm.1

end Theseus.Logic

namespace Theseus.Library.Mini.Wrapper
open Logic Logic.Indexed Iris

structure Cleanup (p : Program) (m inner : Memory) (rest k : Code) (vs : Stack) : Prop where
  normal : ∀ {out}, Intact m inner out → To p (.live (.drop :: rest) (.unit :: vs) out)
    (.live k (.unit :: vs) (close m out))
  unwind : ∀ {out ex}, Intact m inner out → To p (.live (.propagate ex :: .drop :: rest) vs out)
    (.live (.propagate ex :: k) vs (close m out))

variable {p : Program} {start : Theseus.State} {m inner : Memory} {s : Site} {q : State}
  {n : Nat} {last : Option Item} {b : Budget} {k rest : Code} {vs : Stack}
  {i : Info} {a x y : Expr} {γ : GName}

theorem Frame.input (f : Frame m inner) (src : Grow.Input Tracked.Members m s q last) :
    Grow.Input Tracked.Members inner s q last := by
  cases last with
  | none => trivial
  | some item =>
    rcases src with borrowed|⟨mem,fit,no⟩
    · exact .inl borrowed
    · exact .inr ⟨mem.transport (fun _ _ => f.prior _) f.runtime,fit,no⟩

end Theseus.Library.Mini.Wrapper

/-! Check the arithmetic of the local capacity declaration and both
updates, including doubling near the upper bound before the clamp. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed

def localSite (m : Memory) (s : Site) (x : Item) : Automatic.Site :=
  ⟨"d18",(body m s x).blocks,{},(Method.frame cls s.loc (arg x) m).scopes⟩
def table (m : Memory) (s : Site) (x : Item) (n : Nat) :=
  let a := localSite m s x
  a.install (a.liveInt n)

variable {p : Program} {m out : Memory} {s : Site} {q : State} {x : Item} {n : Nat} {b : Block}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem local_size : (localSite m s x).blocks.size = m.blocks.size+1 := size (x := x)
theorem nonzero : (localSite m s x).blocks.size ≠ 0 := by rw [local_size];omega
theorem frame (h : Ready m s q) :
    Wrapper.Frame m ((localSite m s x).install b) := by
  have length := local_size (m := m) (s := s) (x := x)
  refine ⟨by simp only [Automatic.Site.install,Array.size_push,length],?_,
    Method.runtime (a := s.loc) (cls := cls) (arg := arg x) h.runtime⟩
  intro j lt
  have low : j < (localSite m s x).blocks.size := by omega
  simp only [Automatic.Site.install,Array.getElem?_push,ite_eq_right (Nat.ne_of_lt low)]
  exact Method.prior (arg := arg x) lt

theorem view (h : Ready m s q) :
    Inside ((localSite m s x).install b) s q := by
  have f := frame (x := x) (b := b) h
  have current := h.extend f.prior f.runtime
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  have small := local_size (m := m) (s := s) (x := x)
  have ctx : Context ((localSite m s x).install b) s q := by
    refine ⟨m.blocks.size,rfl,by omega,h.outside,?_⟩
    simp only [Automatic.Site.install,Array.getElem?_push,
      ite_eq_right (show m.blocks.size ≠ (localSite m s x).blocks.size by omega)]
    simp [localSite,body,arg,Method.frame,Memory.enter,Method.Arg.attach]
  exact ctx.inside current.vector

theorem double (h : Ready m s q) (le : q.size < limit) (room : m.blocks.size+2 ≤ 2^31) :
    Exec p Source.pushNext (body m s x) (table m s x (2*q.size)) := by
  let a := localSite m s x
  have verySmall : a.blocks.size < 2^31 := by rw [show a.blocks.size = _ from local_size];omega
  have read := (view (x := x) (b := a.reservedInt) h).loadCount (p := p) "115:20"
  have value : Eval p Source.pushDouble (a.install a.reservedInt) (.num (2*q.size : Nat))
      (a.install a.reservedInt) := by
    refine Eval.binary (x := 2) (y := q.size) Eval.lit read rfl rfl rfl ?_
    change (arithmetic .int (2*(q.size : Int))).bind (fun v => Except.ok (_,v)) = _
    rw [arithmetic_int (grow_fits le).1]
    simp [Except.bind]
  exact Automatic.Site.initInt (s := a) nonzero verySmall value (by intro i e bad; cases bad)

theorem one (h : Ready m s q) : Exec p Source.pushOne (table m s x n)
    (table m s x (if n = 0 then 1 else n)) := by
  let a := localSite m s x
  have rt : a.before.constantFloor = none := h.body (arg := arg x) |>.runtime
  have test : Eval p (Source.countTest "116:9" "==" "d18" (.lit (Source.info "116:17") 0))
      (table m s x n) (boolean ((n : Int) == 0)) (table m s x n) :=
    Eval.binary (x := n) (y := 0) (Automatic.Site.readInt (s := a) nonzero rt)
      Eval.lit rfl rfl rfl rfl
  split
  · next zero =>
    simp only [zero,Int.ofNat_zero,beq_self_eq_true] at test
    subst n
    intro k vs
    exact (select test).trans (Automatic.Site.writeInt (s := a) nonzero rt Eval.lit _ _)
  · next nz =>
    rw [beq_eq_false_iff_ne.mpr (show (n : Int) ≠ 0 by omega)] at test
    exact no_branch test

theorem clamp (h : Ready m s q) : Exec p Source.pushClamp (table m s x n)
    (table m s x (min limit n)) := by
  let a := localSite m s x
  have rt : a.before.constantFloor = none := (h.body (arg := arg x)).runtime
  have test : Eval p (Source.countTest "117:9" ">" "d18" (.lit (Source.info "117:16") limit))
      (table m s x n) (boolean ((n : Int) > limit)) (table m s x n) :=
    Eval.binary (x := n) (y := limit) (Automatic.Site.readInt (s := a) nonzero rt)
      Eval.lit rfl rfl rfl rfl
  by_cases le : n ≤ limit
  · rw [decide_eq_false (show ¬(n : Int) > limit by omega)] at test
    rw [Nat.min_eq_right le]
    exact no_branch test
  · rw [decide_eq_true (show (n : Int) > limit by omega)] at test
    rw [Nat.min_eq_left (show limit ≤ n by omega)]
    intro k vs
    exact (select test).trans (Automatic.Site.writeInt (s := a) nonzero rt Eval.lit _ _)

/-! Set the next capacity and leave the local capacity block and
receiver on either exit of copy_and_grow. -/
theorem prepare (link : p = App.program) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+2 ≤ 2^31)
    (no : ¬q.size < q.cap) (le : q.size < limit) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live (.eval Source.pushCall :: .drop :: tail k) vs (table m s x (next q))) := by
  have path := full (i := i) link h borrow hd ordinary (by omega) no
  rw [beq_eq_false_iff_ne.mpr (show (q.size : Int) ≠ limit by omega)] at path
  refine path.trans ((Exec.skip _ _).trans ?_)
  refine (double (x := x) h le room _ _).trans ((one h _ _).trans ((clamp h _ _).trans ?_))
  exact Segment.one rfl rfl

theorem leaves (intact : Wrapper.Intact m (table m s x n) out) :
    out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = Wrapper.close m out := by
  let a := localSite m s x
  let old : Memory := ⟨out.blocks,(Method.frame cls s.loc (arg x) m).scopes⟩
  have argAt : out.blocks[a.blocks.size]? = some (some (a.liveInt n)) :=
    (intact.kept _ (by unfold a; rw [local_size];omega) (by unfold a; rw [local_size];omega)).trans
      (a.present _)
  have self : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    refine (intact.kept _ (by omega) (by omega)).trans ?_
    simp only [table,Automatic.Site.install,Array.getElem?_push,
      ite_eq_right (show m.blocks.size ≠ (localSite m s x).blocks.size by rw [local_size];omega)]
    simp [localSite,body,arg,Method.frame,Memory.enter,Method.Arg.attach]
  have plain : Dynamic.Plain (a.liveInt n) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have back : out.leave = Dynamic.released old (m.blocks.size+1) := by
    have leave : out.leave = Method.release old a.blocks.size := by
      simp only [Memory.leave,intact.scopes,table,Automatic.Site.install,localSite];rfl
    have scalar : Method.release old a.blocks.size = old.expire a.blocks.size := by
      simp [Method.release,show old.blocks[a.blocks.size]? = _ from argAt,
        Automatic.Site.liveInt,Automatic.Site.reservedInt]
    rw [leave,scalar,plain.expire (m := old) argAt,show a.blocks.size = _ from local_size]
  have first : out.leave.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    rw [back,Dynamic.released_other _ (by omega)]
    exact self
  refine ⟨?_,?_,?_⟩
  · simp [Memory.actions,intact.scopes,table,Automatic.Site.install,localSite,Memory.noExits]
  · simp [back,Dynamic.released,old,Method.frame,Method.scope,Memory.actions,Memory.noExits]
  · rw [back] at first ⊢
    exact Method.release_param (m := ⟨(Dynamic.released old (m.blocks.size+1)).blocks,m.scopes⟩)
      (t := .ptr ty) (v := .ptr s.loc) first

theorem cleanup : Wrapper.Cleanup p m (table m s x n) (tail k) k vs := by
  constructor
  · intro out intact
    obtain ⟨a,b,back⟩ := leaves intact
    rw [← back]
    refine To.step (u := .live (tail k) vs out) rfl rfl ((To.leave a).trans ?_)
    exact To.step (u := .live (.leave :: k) (.unit :: vs) out.leave) rfl rfl (To.leave b)
  · intro out ex intact
    obtain ⟨a,b,back⟩ := leaves intact
    rw [← back]
    exact (Arguments.propagate (rest := .endCall pushName .void :: k) rfl a).trans
      (Arguments.propagate rfl b)

end Theseus.Library.Mini.Push
