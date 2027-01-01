import M05Access

/-! The allocation policy call in append precedes both the new-expression
and evaluation of the destination. Its successful path spends a credit
even if copying subsequently throws. -/
namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

def arg (src : Item) := Method.Arg.record "d7" trackedCls src.loc
abbrev localAt (m : Memory) (s : Site) (src : Item) := localMem s (arg src) m
def exit (k : Code) : Code := .leave :: .endCall appendName .void :: k
def writes (k : Code) : Code := .exec Source.appendWrite :: .exec Source.appendInc :: exit k
def tail (k : Code) : Code := .drop :: writes k

def charged (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) :=
  Method.padded (Charge.allocation.updated (localAt m s src) q.plan b) 1

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem check (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (.invoke (Source.info "58:5" .void) allocationName [0] :: tail k)
        (.ptr q.plan.loc :: vs) (localAt m s src)) := by
  have r := h.layout.vector.direct
  obtain ⟨_,root,_⟩ := borrow.root
  refine (Method.enter (arg := arg src) (code := Source.append.body) (cls := cls) (result := .void)
    rfl (Source.append_def link) ordinary h.runtime room ⟨_,root.element⟩
    r.mostDerived (r.checkCall (.inl rfl)) r.recordName hd).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  let recv := Source.addr "58:5" planTy (Source.deref "58:5" planTy (Source.load "58:5" Source.plan))
  refine To.step (u := .live (.eval (.call (Source.info "58:5" .void) allocationName [recv]) ::
    tail k) vs (localAt m s src)) rfl rfl ?_
  have inside := h.vector.inside (arg := arg src) (by change "d7" ≠ "this"; decide)
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  have call : Eval p recv (localAt m s src) (.ptr q.plan.loc) (localAt m s src) :=
    Object.addressOf (Eval.dereference (inside.loadPlan _) current.layout.direct.designate)
      current.layout.direct.address
  exact Arguments.call1.trans (call _ _)

theorem size : (localAt m s src).blocks.size = m.blocks.size + 1 := by
  simp [localAt,localMem,Method.frame,Method.Arg.attach,arg,Memory.enter]

theorem paid (plan : PlanAt m q.plan b) :
    PlanAt (charged m s q src b) q.plan (b.spend .allocation) ∧
    Changes (localAt m s src) (charged m s q src b) 1 q.plan.owns := by
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime plan.destroyed.runtime)
  obtain ⟨updated,h⟩ := Charge.update .allocation current
  exact ⟨updated.padded,h.trans (Changes.holes _ 1 _)⟩

theorem charge (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (writes k) vs (charged m s q src b)) := by
  refine (check link h plan borrow hd ordinary (by omega)).trans ?_
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  refine (Charge.success .allocation (order := [0]) (vs := vs) (k := tail k)
    (stack := .ptr q.plan.loc :: vs) link current legal ok rfl (ordinary _ _)
    (by rw [size]; exact room)).trans ?_
  exact Segment.one rfl rfl

theorem read (plan : PlanAt m q.plan b) :
    Eval p Source.appendArg (charged m s q src b).enter (.loc src.loc) (charged m s q src b).enter := by
  apply Eval.var
  simp only [Memory.lookup,Memory.enter,(paid (src := src) plan).2.scopes]
  rfl

theorem retained (plan : PlanAt m q.plan b) (borrow : Tracked.Members m q.plan src)
    (apart : ∀ j, src.owns j → ¬q.plan.owns j) :
    Tracked.Members (charged m s q src b) q.plan src := by
  have current : Tracked.Members (localAt m s src) q.plan src :=
    borrow.transport (fun _ _ lt => Method.prior lt) (Method.runtime borrow.plan.runtime)
  obtain ⟨updated,effect⟩ := paid (s := s) (src := src) plan
  exact current.transport (fun j hit lt => effect.same j lt (apart j hit)) updated.destroyed.runtime

end Theseus.Library.Mini.Append

/-! A failed append installs the exception after all temporary holes.
Allocation failure keeps both credits. Copy failure keeps the allocation
debit. In both cases the entire original vector remains readable. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code} {d : Nat}

theorem Ready.replan (h : Ready m s q) (plan : PlanLayout out q.plan)
    (keep : ∀ j, q.owns s j → Kept m out j) : Ready out s q := by
  have rt := plan.direct.runtime
  refine Ready.build (h.vector.transport (fun j hit => keep j (.inl hit)) rt) plan ?_
    (fun x hx => (h.items x hx).transport
      (fun j hit => keep j (.inr (.inr ⟨x,hx,hit⟩))) rt)
    h.layout.legal h.layout.external h.layout.distinct
  have saved : q.cap ≠ 0 → out.blocks[q.table]? = m.blocks[q.table]? := by
    intro nz
    have hit : q.owns s q.table := .inr (.inl ⟨nz,rfl⟩)
    exact keep _ hit (h.present (.inl hit))
  have table := h.table
  rcases q with ⟨r,j,xs,cap⟩
  cases table with
  | zero => exact .zero
  | live t => exact Backing.transport (.live t) (saved (Nat.ne_of_gt t.positive)) rt

namespace Append
open Theseus.Library.Dynamic Dynamic.Rollback

def unwind (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (d : Nat) (code : Int) (k : Code) (vs : Stack) :=
  ∃ out, To p start (.live (.propagate (Catch.object out.blocks.size) :: k) vs
      (install out (errorBlock code))) ∧
    Changes m out d q.plan.owns ∧ Ready out s q ∧ PlanAt out q.plan b

theorem abort {rest : Code} {start : Theseus.State} {code : Int} (h : Ready m s q)
    (plan : PlanAt out q.plan b) (c : Changes (localAt m s src) out d q.plan.owns)
    (next : nextUnwind (Catch.object out.blocks.size) rest = .cleanup [.leave] (.endCall appendName .void :: k))
    (run : To p start (.live (.propagate (Catch.object out.blocks.size) :: rest) vs
      (install out (errorBlock code)))) :
    unwind p start m s q b (d+1) code k vs := by
  have free : ¬q.plan.owns m.blocks.size := fun own => h.outside (.inr own)
  obtain ⟨frame,change⟩ := Method.Returning.changed c rfl free
  obtain ⟨live,eq⟩ := frame.install (errorBlock code)
  have after := plan.restore h.runtime free
  refine ⟨Method.restored m out,?_,change,
    h.replan after.layout (fun _ hit lt => change.same _ lt (h.layout.external _ hit)),after⟩
  have size : (Method.restored m out).blocks.size = out.blocks.size := by simp [Method.restored]
  rw [size,← eq]
  exact run.trans (live.unwind next)

theorem denied (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (zero : b.allocations = 0) (room : m.blocks.size + 3 ≤ 2^31)
    (safe : escapesCleanup (Catch.object (m.blocks.size+2)) k = false) :
    unwind p (.live (.invoke i appendName order :: k) stack m) m s q b 2 71 k vs := by
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  refine abort (rest := tail k) (src := src) (d := 1) h current.padded (Changes.holes _ _ _) rfl ?_
  refine (check link h plan borrow hd ordinary (by omega)).trans ?_
  have thrown := Charge.exception .allocation (i := Source.info "58:5" .void) (order := [0])
    (vs := vs) (k := tail k) (stack := .ptr q.plan.loc :: vs) link current zero rfl
    (ordinary _ _) (by rw [size]; exact room) (by rw [size]; exact safe)

  have eq : (Method.padded (localAt m s src) 1).blocks.size = (localAt m s src).blocks.size+1 :=
    Object.holes_size _ _
  rw [eq]
  exact thrown

end Append
end Theseus.Library.Mini

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

def make (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) : Tracked.Build :=
  ⟨charged m s q src b,q.plan,src.value⟩

def rest (k : Code) : Code := .drop :: .exec Source.appendInc :: exit k
def assign (k : Code) : Code :=
  .eval Source.appendLeft :: .binary (Source.info "59:5" ptrTy .lvalue) "=" true ::
    .leave :: rest k

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem start :
    To p (.live (writes k) vs m) (.live (.eval Source.appendRight :: assign k) vs m.enter) := by
  let i := Source.info "59:5" ptrTy .lvalue
  let e := Expr.binary i "=" Source.appendLeft Source.appendRight
  refine To.step (u := .live (.eval (.cleanup i e) :: rest k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval e :: .leave :: rest k) vs m.enter) rfl rfl ?_
  exact Segment.one rfl rfl

theorem failed (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (zero : b.copies = 0)
    (room : m.blocks.size + 8 ≤ 2^31) (safe : escapesCleanup (Catch.object (m.blocks.size+7)) k = false) :
    unwind p (.live (.invoke i appendName order :: k) stack m) m s q (b.spend .allocation) 7 72 k vs := by
  let f := make m s q src b
  obtain ⟨paid,change⟩ := paid (src := src) (s := s) plan
  have sz : f.m.blocks.size = m.blocks.size+2 := by
    change (charged m s q src b).blocks.size = _
    rw [change.size,size]
  have ex : f.ex = Catch.object (m.blocks.size+7) := by rw [Tracked.Build.ex,sz]
  refine abort (out := Method.padded f.m 5) (rest := rest k) (d := 6) h paid.padded
    (change.trans (Changes.holes _ 5 _)) rfl ?_
  refine (charge link h plan borrow hd ordinary legal ok (by omega)).trans (start.trans ?_)
  have throw := Tracked.Build.failed_scope (f := f) (src := src) (k := assign k) (rest := rest k)
    (s := (Source.info "59:15").atLoc) (t := (Source.info "59:19").atLoc) (vs := vs)
    link paid (retained plan borrow apart) rfl ((Budget.untouched (c := .allocation) b).1.trans zero)
    (by rw [sz];exact room) (read plan) (fun a v => ordinary a v)
    (by rw [ex]; exact safe) rfl
  rw [show (Method.padded f.m 5).blocks.size = f.m.blocks.size+5 from Object.holes_size _ _]
  exact throw

def result (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) :=
  ((make m s q src b).adjusted (b.spend .allocation)).allocated

theorem copied (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (room : m.blocks.size + 7 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (assign k) (.ptr (make m s q src b).x.loc :: vs) (result m s q src b).enter) := by
  let f := make m s q src b
  obtain ⟨paid,change⟩ := paid (src := src) (s := s) plan
  refine (charge link h plan borrow hd ordinary legal ok (by omega)).trans (start.trans ?_)
  refine Tracked.Build.new_copy (f := f) (s := (Source.info "59:15").atLoc)
    (t := (Source.info "59:19").atLoc) link paid (retained plan borrow apart) rfl
    (legal.spend _) (by rw [(Budget.untouched (c := .allocation) b).1]; exact available) ?_ (read plan) (fun a v => ordinary a v)
  change (charged m s q src b).blocks.size + 5 ≤ _
  rw [change.size,size]
  exact room

end Theseus.Library.Mini.Append

namespace Theseus.Library.Mini.Source

def decrement := Stmt.eval (.binary (info "149:5" .int .lvalue) "-=" (field "149:5" count)
  (.lit (info "149:10") 1))
def lastPointer := read "150:12" ptrTy (entry "150:12" (load "150:17" count))
def deleteLast := Expr.deleteObj (info "150:5" .void) false lastPointer
def resetLast := Stmt.eval (.binary (info "151:5" ptrTy .lvalue) "="
  (entry "151:5" (load "151:10" count)) (null "151:15" ptrTy))
def popBody := [decrement,Stmt.eval deleteLast,resetLast]
def pop : Func := ⟨popName,[receiver ty],.void,.seq [.block popBody],true⟩

def nonempty := Expr.binary (info "155:12" .bool) ">" (load "155:12" count) (.lit (info "155:16") 0)
def popCall := Expr.call (info "155:19" .void) popName [addr "155:19" ty (self "155:19")]
def iteration := Stmt.block [.eval popCall]
def clearLoop := Stmt.loop nonempty iteration .skip true
def clear : Func := ⟨clearName,[receiver ty],.void,.seq [.block [clearLoop]],true⟩

variable {p : Program} (link : p = App.program)
include link
theorem pop_def : p.funcs.find? (·.name == popName) = some pop := by subst p; rfl
theorem clear_def : p.funcs.find? (·.name == clearName) = some clear := by subst p; rfl

end Theseus.Library.Mini.Source

/-! The vector is transiently shorter before delete. Its old last
slot still contains the pointer and the element is still live. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {j : Nat}
  {phase : Phase} {p : Program} {t : Block}

theorem Ready.positive (h : Ready m s (q.push x) phase) : 0 < q.cap := by
  have le := h.layout.legal.space
  rw [State.push_size] at le
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) le

theorem Ready.fullTable (h : Ready m s (q.push x) phase) :
    ∃ t, LiveTable m q.table t (q.items ++ [x]) q.cap := by
  have table := h.table
  have get : ∀ {j xs cap}, Backing m j xs cap → 0 < cap → ∃ t, LiveTable m j t xs cap := by
    intro j xs cap actual pos
    cases actual with
    | zero => omega
    | live tab => exact ⟨_,tab⟩
  exact get table h.positive

theorem Ready.tab_owns (h : Ready m s (q.push x) phase) : (q.push x).dynamic q.table :=
  .inl ⟨Nat.ne_of_gt h.positive,rfl⟩

theorem Ready.item_owns (q : State) (mem : x.owns j) : (q.push x).dynamic j :=
  .inr (State.inside_push.mpr (.inr mem))

theorem Ready.last (h : Ready m s (q.push x) phase) : ItemAt m q.plan x :=
  h.items x (by simp [State.push])

theorem Ready.tab_ne (h : Ready m s (q.push x) phase) (own : s.owns j) : j ≠ q.table :=
  fun eq => h.layout.distinct j own (eq.symm ▸ h.tab_owns)

theorem Ready.tab_noitem (h : Ready m s (q.push x) phase) (mem : x.owns j) : j ≠ q.table :=
  fun eq => h.layout.legal.distinct (State.inside_push.mpr (.inr (eq ▸ mem)))

theorem Ready.tab_noplan (h : Ready m s (q.push x) phase) : ¬ q.plan.owns q.table :=
  h.layout.external _ (.inr h.tab_owns)

theorem Ready.last_noplan (h : Ready m s (q.push x) phase) (j : Nat) (mem : x.owns j) :
    ¬ q.plan.owns j := h.layout.external _ (.inr (Ready.item_owns q mem))

theorem Site.ownsCount (s : Site) : s.owns s.count.block := by simp [Site.owns,Site.count]

namespace Pop

def lower (m : Memory) (s : Site) (q : State) (x : Item) :=
  put m s.count (OneField.member s.root 16 .int (.num (q.push x).size)) (.num q.size)

theorem effect (h : Ready m s (q.push x) phase) :
    Reclaim m (lower m s q x) 0 (fun j => s.count.block = j) (fun _ => False) :=
  Reclaim.write h.vector.count _ rfl

theorem before (h : Ready m s (q.push x) phase) (ctx : Context m s (q.push x)) :
    Exec p Source.decrement m (lower m s q x) := by
  have eq : ((q.push x).size : Int) - 1 = q.size := by rw [State.push_size]; simp
  have fits : Fits (((q.push x).size : Int) - 1) := by
    have lo := h.layout.legal.before.space
    have hi := h.layout.legal.limit
    change q.cap ≤ limit at hi
    unfold Fits
    unfold limit at hi
    omega
  have one : Eval p (.lit (Source.info "149:10") 1) m (.num 1) m := Eval.lit
  have sub := eval_subtract (i := Source.info "149:5" .int .lvalue) rfl one
    ((ctx.inside h.vector).count "149:5") h.vector.count fits
  rw [eq] at sub
  exact Exec.discard sub

theorem vector (v : VectorAt m s (q.push x) phase) :
    VectorAt (lower m s q x) s q phase := by
  have rt := v.count.runtime
  have root := v.layout.direct.transport (out := lower m s q x)
    (by simp [lower,put,Site.loc,Site.count]) rt
  have plan := v.plan.transport (out := lower m s q x)
    (by simp [lower,put,Site.plan,Site.count]) rt
  have data := v.data.transport (out := lower m s q x)
    (by simp [lower,put,Site.data,Site.count]) rt
  have count := v.count.after (w := .num q.size) trivial
  have capacity := v.capacity.transport (out := lower m s q x)
    (by simp [lower,put,Site.capacity,Site.count]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,capacity.present⟩⟩,
    plan,data,count,capacity⟩

theorem lowered (h : Ready m s (q.push x) phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) (plan : PlanAt m q.plan b) :
    let mid := lower m s q x
    Context mid s (q.push x) ∧ ItemAt mid q.plan x ∧ PlanAt mid q.plan b ∧
    LiveTable mid q.table t (q.items ++ [x]) q.cap := by
  have change := effect h
  have wide : Reclaim m (lower m s q x) 0 ((q.push x).touches s) (fun _ => False) :=
    change.mono (by rintro j rfl; exact .inl (.inl s.ownsCount)) (fun _ a => a)
  refine ⟨ctx.keep wide (fun _ a => a),
    h.last.transport ?_ h.runtime,plan.transport ?_ h.runtime,tab.positive,tab.legal,tab.space,
    tab.table.transport (change.same _ (h.present (.inl (.inr h.tab_owns)))
      (h.tab_ne s.ownsCount)) h.runtime⟩
  · intro j own lt
    exact change.same j lt (fun eq => h.layout.distinct j (eq ▸ s.ownsCount) (Ready.item_owns q own))
  · intro j own lt
    exact change.same j lt (fun eq => h.layout.external j (.inl (eq ▸ s.ownsCount)) own)

theorem pointer (v : VectorAt m s q phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) :
    Eval p Source.lastPointer m (.ptr x.loc) m :=
  tab.table.read ((ctx.inside v).loadData _) ((ctx.inside v).loadCount _)
    (slots_live (by simp [State.size]) _)

def reset (m : Memory) (q : State) (t : Block) := put m ⟨q.table,q.size⟩ t (.ptr .null)

theorem unbind (v : VectorAt m s q phase) (ctx : Context m s (q.push x))
    (tab : LiveTable m q.table t (q.items ++ [x]) q.cap) :
    Exec p Source.resetLast m (reset m q t) := by
  have atIndex := slots_live (xs := q.items ++ [x]) (x := x) (i := q.size)
    (by simp [State.size]) q.cap
  have lhs := tab.table.at_index (p := p) (ia := Source.info "151:5" ptrTy .lvalue)
    ((ctx.inside v).loadData "151:5") ((ctx.inside v).loadCount "151:10") atIndex
  exact Exec.discard (eval_assign (Eval.cast Eval.lit (by decide) rfl)
    lhs (tab.table.slot _ _ atIndex))

end Pop
end Theseus.Library.Mini

/-! Assignment after a side-effecting right operand. The location and
permission are checked in the resulting store. A throwing right operand
can instead unwind without evaluating the left operand. -/
namespace Theseus.Logic.Indexed

variable {p : Program} {m out : Memory} {a : Addr} {b : Block} {t : Ty}
  {i : Info} {g : Nat} {v w : Value} {l r : Expr} {k : Code} {vs : Stack}

theorem finish_assign (lhs : Eval p l out (.loc a) out) (slot : Slot out a b g t .live w) :
    To p (.live (.eval l :: .binary i "=" true :: k) (v :: vs) out)
      (.live k (.loc a :: vs) (put out a b v)) := by
  refine (lhs _ _).trans (Segment.one ?_ rfl)
  change [applyBinary i "=" true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty "=" (.loc a) v = .ok (put out a b v, .loc a) := by
    simp [binaryOp,show isAssign "=" = true by rfl,slot.modifiable,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem assign_after (rhs : Eval p r m v out) (lhs : Eval p l out (.loc a) out)
    (slot : Slot out a b g t .live w) : Eval p (.binary i "=" l r) m (.loc a) (put out a b v) := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  exact (rhs _ _).trans (finish_assign lhs slot)

end Theseus.Logic.Indexed

/-! Only the spare slot and the count change after the copy. In
particular all earlier element identities and borrows survive. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {p : Program}
  {t : Block} {k : Code} {vs : Stack} {j : Nat}

theorem State.Legal.push (h : q.Legal) (space : q.size < q.cap) (fits : Fits x.value)
    (fresh : ∀ j, x.owns j → ¬ q.dynamic j) : (q.push x).Legal := by
  refine ⟨by rw [State.push_size];exact space,h.limit,?_,?_,?_⟩
  · intro y hy
    simp only [State.push,List.mem_append,List.mem_singleton] at hy
    rcases hy with hit|rfl
    · exact h.representable _ hit
    · exact fits
  · refine List.pairwise_append.mpr ⟨h.separate,by simp,?_⟩
    rintro y hy z hz
    obtain rfl := List.mem_singleton.mp hz
    exact fun j owned hit => fresh j hit (.inr ⟨y,hy,owned⟩)
  · intro mem
    rcases State.inside_push.mp mem with old|new
    · exact h.distinct old
    · exact fresh _ new (.inl ⟨by omega,rfl⟩)

namespace Append

def bind (m : Memory) (q : State) (t : Block) (x : Item) :=
  put m ⟨q.table,q.size⟩ t (.ptr x.loc)

def increase (m : Memory) (s : Site) (q : State) (x : Item) :=
  put m s.count (OneField.member s.root 16 .int (.num q.size)) (.num (q.push x).size)

theorem vector (v : VectorAt m s q) :
    VectorAt (increase m s q x) s (q.push x) := by
  have rt := v.count.runtime
  have root := v.layout.direct.transport (out := increase m s q x)
    (by simp [increase,put,Site.loc,Site.count]) rt
  have plan := v.plan.transport (out := increase m s q x)
    (by simp [increase,put,Site.plan,Site.count]) rt
  have data := v.data.transport (out := increase m s q x)
    (by simp [increase,put,Site.data,Site.count]) rt
  have count := v.count.after (w := .num (q.push x).size) trivial
  have capacity := v.capacity.transport (out := increase m s q x)
    (by simp [increase,put,Site.capacity,Site.count]) rt
  exact ⟨⟨root,⟨_,plan.present⟩,⟨_,data.present⟩,⟨_,count.present⟩,⟨_,capacity.present⟩⟩,
    plan,data,count,capacity⟩

theorem increment (v : VectorAt m s q) (ctx : Context m s q) (legal : (q.push x).Legal) :
    Exec p Source.appendInc m (increase m s q x) := by
  have eq : (q.size : Int) + 1 = (q.push x).size := by rw [State.push_size]; simp
  have fits : Fits ((q.size : Int) + 1) := by
    have le := Nat.le_trans legal.space legal.limit
    rw [State.push_size] at le
    unfold Fits
    unfold limit at le
    omega
  have one : Eval p (.lit (Source.info "60:10") 1) m (.num 1) m := Eval.lit
  have step := eval_increase (i := Source.info "60:5" .int .lvalue) rfl one
    ((ctx.inside v).count "60:5") v.count fits
  rw [eq] at step
  exact Exec.discard step

theorem write (v : VectorAt m s q) (ctx : Context m s q)
    (tab : LiveTable m q.table t q.items q.cap) (space : q.size < q.cap) :
    To p (.live (assign k) (.ptr x.loc :: vs) m.enter)
      (.live (.exec Source.appendInc :: exit k) vs (bind m q t x)) := by
  have table := tab.table.transport (out := m.enter) rfl v.count.runtime
  have here := ctx.enter.inside (v.transport (out := m.enter) (fun _ _ _ => rfl) v.count.runtime)
  have idx := slots_spare (xs := q.items) (Nat.le_refl _) space
  have lhs := table.at_index (p := p) (ia := Source.info "59:5" ptrTy .lvalue)
    (here.loadData "59:5") (here.loadCount "59:10") idx
  refine (finish_assign (v := .ptr x.loc) (vs := vs) (k := .leave :: rest k)
    (i := Source.info "59:5" ptrTy .lvalue) lhs (table.slot _ _ idx)).trans ?_
  exact (Arguments.leave rfl).trans (Segment.one rfl rfl)

end Append
end Theseus.Library.Mini

/-! Publish a freshly constructed element by storing its pointer and
increasing the vector length. These two writes are nonthrowing. -/
namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b : Budget} {p : Program}
  {t : Block} {k : Code} {vs : Stack} {j : Nat}

def targets (s : Site) (q : State) (j : Nat) := q.table = j ∨ s.count.block = j

theorem target (space : q.size < q.cap) (hit : targets s q j) : q.owns s j := by
  rcases hit with eq|rfl
  · exact .inr (.inl ⟨by omega,eq⟩)
  · exact .inl s.ownsCount

theorem stored (h : Ready m s q) (plan : PlanAt m q.plan b)
    (item : ItemAt m q.plan x) (fresh : ∀ j, x.owns j → ¬q.touches s j)
    (space : q.size < q.cap) (fits : Fits x.value)
    (tab : LiveTable m q.table t q.items q.cap) :
    let mid := bind m q t x
    let out := increase mid s q x
    VectorAt mid s q ∧ (q.push x).Legal ∧ Changes m out 0 (targets s q) ∧
      Ready out s (q.push x) ∧ PlanAt out q.plan b := by
  have legal := h.layout.legal.push space fits (fun j own dyn => fresh j own (.inl (.inr dyn)))
  have dyn : q.dynamic q.table := .inl ⟨by omega,rfl⟩
  have diff (j) (own : s.owns j) : q.table ≠ j := by
    rintro rfl
    exact h.layout.distinct _ own dyn
  have disjoint (j) (own : s.owns j) : ¬(q.push x).dynamic j := by
    rintro (tbl|items)
    · exact h.layout.distinct j own (.inl tbl)
    · rcases State.inside_push.mp items with old|new
      · exact h.layout.distinct j own (.inr old)
      · exact fresh j new (.inl (.inl own))
  have external (j) (own : (q.push x).owns s j) : ¬q.plan.owns j := by
    rcases State.owns_push.mp own with old|new
    · exact h.layout.external _ old
    · exact fun hit => fresh j new (.inr hit)
  let mid := bind m q t x
  let last := increase mid s q x
  have store := tab.table.slot _ _ (slots_spare (Nat.le_refl _) space)
  have change : Changes m mid 0 (fun j => q.table = j) := Changes.write store _ rfl
  have v : VectorAt mid s q :=
    h.vector.transport (fun j own lt => change.same j lt (diff j own)) h.runtime
  have bump : Changes mid last 0 (fun j => s.count.block = j) := Changes.write v.count _ rfl
  have all : Changes m last 0 (targets s q) :=
    (change.widen (V := targets s q) (fun _ eq => .inl eq)).trans (bump.widen (fun _ eq => .inr eq))
  have after : PlanAt last q.plan b := plan.transport (fun j own lt =>
    all.same j lt (fun hit => h.layout.external _ (target space hit) own)) h.runtime
  refine ⟨v,legal,all,
    Ready.build (vector v) after.layout ?_ ?_ legal external disjoint,after⟩
  · have printed := tab.push space x
    refine Backing.transport (.live printed) (bump.same _ ?_ (Ne.symm (diff _ s.ownsCount))) h.runtime
    rw [change.size]
    exact h.present (.inl (.inr dyn))
  · intro y hy
    have before : ItemAt m q.plan y := by
      have mem : y ∈ q.items ∨ y = x := by simpa [State.push] using hy
      rcases mem with mem|rfl
      · exact h.items y mem
      · exact item
    refine before.transport ?_ h.runtime
    intro j owns lt
    have member : inside (q.push x).items j := ⟨y,hy,owns⟩
    apply all.same j lt
    rintro (rfl|rfl)
    · exact legal.distinct member
    · exact disjoint _ s.ownsCount (.inr member)

theorem publish (h : Ready m s q) (ctx : Context m s q) (plan : PlanAt m q.plan b)
    (item : ItemAt m q.plan x) (fresh : ∀ j, x.owns j → ¬q.touches s j)
    (space : q.size < q.cap) (fits : Fits x.value)
    (tab : LiveTable m q.table t q.items q.cap) :
    ∃ out, To p (.live (assign k) (.ptr x.loc :: vs) m.enter) (.live (exit k) vs out) ∧
      Changes m out 0 (targets s q) ∧ Ready out s (q.push x) ∧ PlanAt out q.plan b := by
  obtain ⟨v,legal,all,after,paid⟩ := stored h plan item fresh space fits tab
  let mid := bind m q t x
  have store := tab.table.slot _ _ (slots_spare (Nat.le_refl _) space)
  have change : Changes m mid 0 (fun j => q.table = j) := Changes.write store _ rfl
  have localCtx : Context mid s q := by
    obtain ⟨j,look,nz,free,pres⟩ := ctx.bound
    exact ⟨j,look,nz,free,(change.same j (Array.getElem?_eq_some_iff.mp pres).choose
      (fun eq => free (.inl (.inr (.inl ⟨by omega,eq⟩))))).trans pres⟩
  exact ⟨_,(write h.vector ctx tab space).trans (increment v localCtx legal _ _),all,after,paid⟩

theorem spare (h : Ready m s q) (space : q.size < q.cap) :
    ∃ t, LiveTable m q.table t q.items q.cap := by
  have get : ∀ {j xs cap}, Backing m j xs cap → xs.length < cap → ∃ t, LiveTable m j t xs cap := by
    intro j xs cap backed room
    cases backed with
    | zero => omega
    | live table => exact ⟨_,table⟩
  exact get h.table space

end Theseus.Library.Mini.Append

namespace Theseus.Library.Mini.Tracked.Build

theorem add (f : Build) (W : Nat → Prop) : Added f.m f.allocated 5 W f.x.owns := by
  refine ⟨rfl,f.extent,?_,fun j lt _ => f.earlier j lt,?_⟩
  · intro j dead
    exact (f.earlier _ (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi outside
    simp only [Item.owns,x] at outside
    exact f.new_slots (by omega) hi

end Theseus.Library.Mini.Tracked.Build

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem identity (plan : PlanAt m q.plan b) :
    (make m s q src b).x = nextItem m src := by
  have eq := (paid (src := src) (s := s) plan).2.size
  rw [size] at eq
  simp [make,Tracked.Build.x,nextItem,eq]

theorem before_write (plan : PlanAt m q.plan b) :
    let out := result m s q src b
    Added (localAt m s src) out 6 q.plan.owns (nextItem m src).owns ∧
    PlanAt out q.plan (nextBudget b) ∧ ItemAt out q.plan (nextItem m src) := by
  let f := make m s q src b
  let g := f.adjusted (b.spend .allocation)
  obtain ⟨atPlan,debit⟩ := paid (s := s) (src := src) plan
  obtain ⟨paidCopy,spent⟩ := Charge.update .copy atPlan
  have ready : PlanAt g.m g.q (nextBudget b) := paidCopy
  have same : g.x = nextItem m src := (f.adjusted_x _).trans (identity plan)
  have change : Changes (localAt m s src) g.m 1 q.plan.owns := debit.trans spent
  have added := g.add q.plan.owns
  have item := Tracked.Build.ready (Tracked.Build.positive ready) ready.destroyed.runtime
  rw [same] at added item
  exact ⟨(Added.changes (A := (nextItem m src).owns) change).trans added
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a),
    ready.transport (fun _ _ lt => g.earlier _ lt) ready.destroyed.runtime,item⟩

theorem fresh (h : Ready m s q) (j) (own : (nextItem m src).owns j) : ¬q.touches s j := by
  intro hit
  have := h.present hit
  simp only [nextItem,Item.owns] at own
  omega

theorem success (link : p = App.program) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (space : q.size < q.cap) (fits : Fits src.value) (room : m.blocks.size + 7 ≤ 2^31) :
    ∃ out, To p (.live (.invoke i appendName order :: k) stack m) (.live k (.unit :: vs) out) ∧
      Added m out 7 (q.touches s) (nextItem m src).owns ∧
      Ready out s (q.push (nextItem m src)) ∧ PlanAt out q.plan (nextBudget b) := by
  let before := result m s q src b
  have begin := copied (i := i) link h plan borrow apart hd ordinary legal ok available room
  rw [identity plan] at begin
  obtain ⟨changed,charged,item⟩ := before_write (s := s) (src := src) plan
  have current : Ready before s q :=
    (h.body (arg := arg src)).replan charged.layout
      (fun j own lt => changed.same j lt (h.layout.external _ own))
  obtain ⟨t,tab⟩ := spare current space
  have ctx : Context before s q := by
    have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
    have lookup : before.lookup "this" = (localAt m s src).lookup "this" := by
      simp only [Memory.lookup,show before.scopes = _ from changed.scopes]
    refine ⟨m.blocks.size,lookup.trans rfl,by omega,h.outside,?_⟩
    rw [show before.blocks[m.blocks.size]? = _ from changed.same _ (by rw [size];omega)
      (fun own => h.outside (.inr own))]
    simp [localAt,localMem,Method.frame,arg,Method.Arg.attach,Memory.enter]
  obtain ⟨out,run,delta,after,finalPlan⟩ :=
    publish (p := p) (vs := vs) (k := k) current ctx charged item (fresh h) space fits tab
  have addition := (changed.widen (V := q.touches s) (fun _ hit => .inr hit)).after
    delta (fun _ hit => .inl (target space hit))
  obtain ⟨exit,change⟩ := addition.restore rfl h.outside
  have free : ¬(q.push (nextItem m src)).touches s m.blocks.size := by
    rw [State.touches_push]
    exact not_or_intro h.outside (by simp only [nextItem,Item.owns];omega)
  exact ⟨Method.restored m out,begin.trans (run.trans (exit.normal (by decide))),change,
    after.restore h.runtime free,finalPlan.restore h.runtime (fun hit => h.outside (.inr hit))⟩

end Theseus.Library.Mini.Append

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed Iris Iris.BI
variable {m : Memory} {s : Site} {q : State} {src : Item} {b c : Budget} {p : Program}
  {k : Code} {vs : Stack} {start : Theseus.State} {γ : GName}

theorem read_source (h : Ready m s q) (input : Input Tracked.Members m s q src) :
    Tracked.Members m q.plan src ∧ Fits src.value ∧ ∀ j, src.owns j → ¬q.plan.owns j := by
  rcases input with ⟨i,ok⟩|⟨borrow,fits,apart⟩
  · have mem := List.mem_of_getElem? ok
    exact ⟨Tracked.Members.dynamic (h.items src mem),h.layout.legal.representable _ mem,
      fun _ own => h.layout.external _ (.inr (.inr ⟨src,mem,own⟩))⟩
  · exact ⟨borrow,fits,fun j own hit => apart j own (.inr hit)⟩

end Theseus.Library.Mini.Append

/-! A call with two stable operands may evaluate them in either order.
After gathering them the invocation is identical. A nonempty proof of
one such invocation can therefore justify both branches, even when the
body allocates and the final store is existentially quantified. -/
namespace Theseus.Logic
open CoreLife (outgoing mem_outgoing)

variable {p : Program} {i : Info} {fn : String} {order order' : List Nat} {k : Code}
  {vs stack stack' : Stack} {m : Memory} {stop : State} {word : List RollbackTrace.Event}

theorem Segment.reorder
    (run : Segment p (.live (.invoke i fn order :: k) stack m) stop word)
    (step : .live (.invoke i fn order :: k) stack m ≠ stop)
    (same : gather order' stack' = gather order stack) :
    Segment p (.live (.invoke i fn order' :: k) stack' m) stop word := by
  have eq : outgoing p (.live (.invoke i fn order' :: k) stack' m) =
      outgoing p (.live (.invoke i fn order :: k) stack m) := by
    change [(dispatch p (.invoke i fn order') k stack' m).2] =
      [(dispatch p (.invoke i fn order) k stack m).2]
    simp only [dispatch,invokeVirtual,invoke,same]
  have transport (u) (h : Step p .all (.live (.invoke i fn order' :: k) stack' m) u) :
      Step p .all (.live (.invoke i fn order :: k) stack m) u :=
    mem_outgoing.mp (eq ▸ mem_outgoing.mpr h)
  cases run with
  | refl => exact (step rfl).elim
  | next obs rest =>
    exact Segment.next (fun u h => obs u (transport u h)) (fun u h => rest u (transport u h))

theorem Segment.call2 {a b : Expr} {x y : Value}
    (run : Segment p (.live (.invoke i fn [0,1] :: k) (y :: x :: vs) m) stop word)
    (step : .live (.invoke i fn [0,1] :: k) (y :: x :: vs) m ≠ stop)
    (left : Eval p a m x m) (right : Eval p b m y m) :
    Segment p (.live (.eval (.call i fn [a,b]) :: k) vs m) stop word :=
  Arguments.call2 (C := fun s => Segment p s stop word)
    (fun _ _ first rest => first.trans rest)
    (Segment.next (w := []) (v := word) (fun _ _ => rfl)) left right
    (fun _ _ hd => run.reorder step hd)

end Theseus.Logic
