import M09Frontier

/-! Loop invariant for copying a prefix. The temporary and original
share exactly one budget, with disjoint tables and objects. They can
both be read at the loop boundary and immediately before unwinding. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

def names : Prefix.Names := ⟨"d10","d11"⟩
abbrev index := Prefix.index names.cursor
abbrev writes := Prefix.writes
abbrev Frame := Prefix.Frame names
abbrev Progress := Prefix.Progress names

abbrev test := loopTest Source.copyGuard Source.copyStep .skip
abbrev again := Instr.again Source.copyGuard Source.copyStep .skip

def Run (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State) (t : Site)
    (u : State) (j : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out v n c, Passed b n c ∧
    ((v.size = q.size ∧ Progress m out s q t u v j c n 0 ∧
        To p start (.live k vs out)) ∨
     (v.size < q.size ∧ ∃ d code final, Refused c d code final ∧
        Progress m out s q t u v j final n d ∧
        To p start (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock code)))))

variable {p : Program} {m mid out : Memory} {s t : Site} {q u v w : State} {n j d : Nat}
  {b c : Budget} {x : Item} {k : Code} {vs : Stack}

theorem Frame.context (f : Frame m s q t u j b) : Context m s q :=
  Prefix.Frame.context f

/-! Compose any number of completed copies and at most one refused
attempt. Old table entries keep their identities. The effect of an
iteration on earlier slots stays inside the original footprint. -/
theorem Frame.original_free (f : Frame m s q t u j b) {r} (own : q.owns s r) :
    ¬ writes t u j r :=
  Prefix.Frame.original_free f own

theorem Frame.advance (f : Frame m s q t u j b)
    (eff : Added m out (7*n+d) (writes t u j) (inside v.items))
    (start : v.items.take u.size = u.items)
    (size : v.size = u.size + n) (table : v.table = u.table) (cap : v.cap = u.cap)
    (fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r)
    (located : ∀ base, m.blocks.size = base + 7*u.size → Located base u → Located base v)
    (tmp : Ready out t v) (plan : PlanAt out q.plan c) (legal : c.Legal)
    (shared : v.plan = q.plan) (bound : v.size ≤ q.size)
    (values : v.contents = q.contents.take v.size)
    (slot : Slot out ⟨j,0⟩ (index v.size) 0 .int .live (.num v.size)) :
    Progress m out s q t u v j c n d :=
  Prefix.Frame.advance f eff start size table cap fresh located tmp plan legal shared bound values slot

theorem Frame.initial (f : Frame m s q t u j b) : Progress m m s q t u u j b 0 0 :=
  Prefix.Frame.initial f

theorem Progress.prepend (f : Frame m s q t u j b) (a : Progress m mid s q t u v j c 1 0)
    {final : Budget} (z : Progress mid out s q t v w j final n d) :
    Progress m out s q t u w j final (n+1) d :=
  Prefix.Progress.prepend f a z

def tail (k : Code) : Code := .drop :: .exec Source.copyInc :: .leave :: again :: k

def invoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke (Source.info "69:7" .void) appendName [0,1] :: tail k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

theorem Frame.indexAt (f : Frame m s q t u j b) (pos : String) :
    Eval p (Source.readVar pos "d11") m (.num u.size) m :=
  eval_read (Eval.var f.cursor) f.slot (by intro h; cases h)

theorem Frame.guard (f : Frame m s q t u j b) :
    Eval p Source.copyGuard m (boolean (u.size < q.size)) m := by
  have eq : decide ((u.size : Int) < (q.size : Int)) = decide (u.size < q.size) := by simp
  rw [← eq]
  exact Eval.binary (f.indexAt _) ((f.context.inside f.original.vector).loadCount _) rfl rfl rfl rfl

theorem Frame.entry (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) :
    Tracked.Members m.enter u.plan x ∧ Fits x.value ∧ ∀ r, x.owns r → ¬u.plan.owns r := by
  rw [f.shared]
  exact ⟨Tracked.Members.dynamic (f.original.enter.items _ borrow.mem),
    f.original.layout.legal.representable _ borrow.mem,
    fun _ own => f.original.layout.external _ (.inr (.inr ⟨x,borrow.mem,own⟩))⟩

theorem Frame.entered (f : Frame m s q t u j b) : PlanAt m.enter u.plan b := by
  rw [f.shared]
  exact f.plan.enter

theorem call {stop : Theseus.State} (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (ne : invoke m t x k vs ≠ stop) (run : To p (invoke m t x k vs) stop) :
    To p (.live (.exec Source.copyStep :: again :: k) vs m) stop := by
  have left : Eval p (Source.tempAddress "69:7") m.enter (.ptr t.loc) m.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have idx : Eval p (Source.readVar "69:24" "d11") m.enter (.num u.size) m.enter :=
    eval_read (Eval.var (by exact f.cursor))
      (f.slot.transport (out := m.enter) rfl f.original.runtime) (by intro h; cases h)
  have right : Eval p Source.copyArg m.enter (.loc x.loc) m.enter :=
    Eval.cast ((f.context.enter.inside f.original.enter.vector).element
      f.original.enter borrow _ _ idx) (by decide) rfl
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval Source.copyOne :: tail k) vs m.enter) rfl rfl ?_
  exact Segment.call2 run ne left right

theorem Frame.disjoint (f : Frame m s q t u j b) : ¬u.touches t j := f.outside.2

theorem Frame.more (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) : u.size < u.cap :=
  Nat.lt_of_lt_of_le borrow.within f.space

end Theseus.Library.Mini.Copy

namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j d : Nat} {b c : Budget}
  {x : Item} {k : Code} {vs : Stack} {code : Int}

theorem Refused.legal (h : Refused b d code c) (ok : b.Legal) : c.Legal := by
  cases h with
  | allocation => exact ok
  | copy => exact ok.spend _

theorem refusal (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (stop : Refused b d code c)
    (run : Append.unwind p (invoke m t x k vs) m.enter t u c d code (tail k) vs) :
    Run p (.live (.exec Source.copyStep :: again :: k) vs m) m s q t u j b k vs := by
  obtain ⟨mid,thrown,change,after,paid⟩ := run
  let out : Memory := ⟨mid.blocks,m.scopes⟩
  let ex := Catch.object mid.blocks.size
  let raised := Dynamic.install mid (Dynamic.Rollback.errorBlock code)
  have full := call f borrow (by intro eq; cases eq) thrown
  have actions : raised.actions = [] := by
    simp only [raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Dynamic.install out (Dynamic.Rollback.errorBlock code) := by
    simp only [Memory.leave,raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate ex :: tail k) vs raised)
      (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
        (Dynamic.install out (Dynamic.Rollback.errorBlock code))) := by
    rw [← leave]
    exact Arguments.propagate rfl actions
  have restricted : Changes m out d u.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have after' : Ready out t u := after.leaveBlock f.original.runtime
  have plan : PlanAt out q.plan c := by rw [← f.shared]; exact paid.leaveBlock f.original.runtime
  have slot : Slot out ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress : Progress m out s q t u u j c 0 d :=
    f.advance (by rw [Nat.mul_zero,Nat.zero_add]; exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit))))
      List.take_length rfl rfl rfl (fun _ hit => .inl hit) (fun _ _ h => h) after' plan (stop.legal f.legal)
      f.shared f.bound f.values slot
  exact ⟨out,u,0,b,.nil _,.inr ⟨borrow.within,d,code,c,stop,progress,full.trans finished⟩⟩

theorem stop (link : p = App.program) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (halt : Refused b d code c)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 8 ≤ 2^31) :
    Run p (.live (.exec Source.copyStep :: again :: k) vs m) m s q t u j b k vs := by
  obtain ⟨source,_,apart⟩ := f.entry borrow
  have dispatch : Object.Ordinary (tail k) := fun m v => phase m v
  have enough : m.enter.blocks.size+3 ≤ 2^31 := by change m.blocks.size+3 ≤ _; omega
  refine refusal f borrow halt ?_
  cases halt with
  | allocation zero =>
    exact Append.denied (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs)
      link f.tmp.enter f.entered source rfl dispatch zero enough (safe _)
  | copy ok zero =>
    exact Append.failed (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs)
      link f.tmp.enter f.entered source apart rfl dispatch f.legal ok zero room (safe _)

end Theseus.Library.Mini.Copy

/-! The iteration's local block has no pending cleanup after append.
The increment belongs only to the successful path. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def next (m : Memory) (j i : Nat) := put m ⟨j,0⟩ (index i) (.num (i+1 : Nat))

theorem increment (slot : Slot mid ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size))
    (name : mid.lookup "d11" = .ok (.loc ⟨j,0⟩)) (room : u.size < limit) :
    Exec p Source.copyInc mid (next mid j u.size) := by
  have fits : Fits ((u.size : Int)+1) := by unfold Fits; unfold limit at room; omega
  have one : Eval p (.lit (Source.info "70:12") 1) mid (.num 1) mid := Eval.lit
  have left : Eval p (Source.variableAt "70:7" "d11" .int) mid (.loc ⟨j,0⟩) mid := Eval.var name
  have step := eval_increase (i := Source.info "70:7" .int .lvalue) rfl one left slot fits
  rw [show (u.size : Int)+1 = ((u.size+1 : Nat) : Int) by simp] at step
  exact Exec.discard step

theorem inc (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (change : Added m.enter mid 7 (u.touches t) (Append.nextItem m x).owns)
    (ready : Ready mid t (u.push (Append.nextItem m x)))
    (paid : PlanAt mid u.plan (Append.nextBudget b)) :
    let out := next mid j u.size
    Changes mid out 0 (j = ·) ∧
    Slot out ⟨j,0⟩ (index (u.size+1)) 0 .int .live (.num (u.size+1 : Nat)) ∧
    Ready out t (u.push (Append.nextItem m x)) ∧ PlanAt out q.plan (Append.nextBudget b) ∧
    Exec p Source.copyInc mid out := by
  have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
  have slot := f.slot.transport (out := mid) (change.same _ lt f.disjoint) ready.runtime
  have effect : Changes mid (next mid j u.size) 0 (j = ·) :=
    Changes.write slot _ rfl
  have outside : ¬ (u.push (Append.nextItem m x)).touches t j := by
    rw [State.touches_push]
    exact not_or_intro f.disjoint (by simp only [Append.nextItem,Item.owns];omega)
  have name : mid.lookup "d11" = .ok (.loc ⟨j,0⟩) := by
    simp only [Memory.lookup,change.scopes,Memory.enter]
    exact f.cursor
  have bound := Nat.lt_of_lt_of_le (f.more borrow) f.tmp.layout.legal.limit
  refine ⟨effect,slot.after trivial,ready.transport ?_ ready.runtime,?_,increment slot name bound⟩
  · rintro r hit lt
    exact effect.same _ lt (by rintro rfl; exact outside hit)
  · rw [← f.shared]
    exact paid.transport (fun r hit lt => effect.same _ lt (by rintro rfl; exact f.disjoint (.inr hit)))
      ready.runtime

theorem leave (scopes : mid.scopes = m.enter.scopes) :
    To p (.live (.leave :: again :: k) vs mid)
      (.live (test ++ k) vs ⟨mid.blocks,m.scopes⟩) := by
  have empty : mid.actions = [] := by simp only [Memory.actions,scopes,Memory.enter];rfl
  have eq : mid.leave = ⟨mid.blocks,m.scopes⟩ := by simp only [Memory.leave,scopes,Memory.enter];rfl
  refine (To.leave empty).trans ?_
  rw [eq]
  exact To.step (u := .live (.exec .skip :: (test ++ k)) vs ⟨mid.blocks,m.scopes⟩)
    rfl rfl (Exec.skip _ _)

theorem extend (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) :
    (u.push (Append.nextItem m x)).contents =
      q.contents.take (u.push (Append.nextItem m x)).size := by
  rw [State.push_size,List.take_add_one,← f.values]
  have atIndex : q.contents[u.size]? = some x.value := by
    simp only [State.contents,values,List.getElem?_map,show q.items[u.size]? = some x from borrow]
    rfl
  rw [atIndex]
  simp [State.push,State.contents,values,Append.nextItem]

theorem step (link : p = App.program) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (phase : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    ∃ out, Progress m out s q t u (u.push (Append.nextItem m x)) j (Append.nextBudget b) 1 0 ∧
      To p (.live (.exec Source.copyStep :: again :: k) vs m)
        (.live (test ++ k) vs out) := by
  obtain ⟨source,fits,apart⟩ := f.entry borrow
  have ordinary : Object.Ordinary (tail k) := fun m v => phase m v
  obtain ⟨mid,run,effect,ready,paid⟩ := Append.success (i := Source.info "69:7" .void)
    (order := [0,1]) (stack := .loc x.loc :: .ptr t.loc :: vs) (vs := vs)
    link f.tmp.enter f.entered source apart rfl ordinary f.legal ok available (f.more borrow) fits room
  have full := call f borrow (by intro eq; cases eq) run
  obtain ⟨bump,slot,after,afterPlan,add⟩ := inc (p := p) f borrow effect ready paid
  let nextMem := next mid j u.size
  let out : Memory := ⟨nextMem.blocks,m.scopes⟩
  have diff : Added m.enter nextMem 7 (writes t u j) (Append.nextItem m x).owns :=
    (effect.widen (V := writes t u j) (fun _ => Or.inl)).after bump (fun _ => Or.inr)
  have delta : Added m out 7 (writes t u j) (inside (u.push (Append.nextItem m x)).items) := by
    refine ⟨rfl,diff.size,diff.dead,diff.same,?_⟩
    intro r lo hi free
    exact diff.holes r lo hi (fun own => free (State.inside_push.mpr (.inr own)))
  refine ⟨out,?_,full.trans ?_⟩
  · refine f.advance delta ?_ (State.push_size _ _) rfl rfl ?_ (fun _ size old => old.push size)
      (after.leaveBlock f.original.runtime) (afterPlan.leaveBlock f.original.runtime)
      ((f.legal.spend _).spend _) f.shared ?_ (extend f borrow) ?_
    · simp [State.push,State.size]
    · intro r hit
      rcases State.inside_push.mp hit with old|new
      · exact .inl old
      · simp only [Append.nextItem,Item.owns] at new
        exact .inr (by omega)
    · rw [State.push_size]
      exact borrow.within
    · rw [State.push_size]
      exact slot.transport rfl f.original.runtime
  exact To.step (u := .live (.exec Source.copyInc :: .leave :: again :: k) vs mid)
    rfl rfl ((add _ _).trans (leave diff.scopes))

end Theseus.Library.Mini.Copy

/-! Counter arithmetic shared between copy-loop execution and clients
observing the rollback through the public destruction counter. -/
namespace Theseus.Library.Mini.Copy
variable {b c : Budget} {n : Nat}

def Debited (a : Int) (n : Nat) (z : Int) :=
  a < 0 ∧ z = a ∨ 0 ≤ a ∧ 0 ≤ z ∧ z = a - n

theorem Passed.balance (h : Passed b n c) :
    Debited b.allocations n c.allocations ∧ Debited b.copies n c.copies ∧
      c.destroyed = b.destroyed := by
  induction h with
  | nil => unfold Debited; omega
  | @step b c n a x _ ih =>
    by_cases pos : 0 < b.allocations <;> by_cases more : 0 < b.copies <;>
      simp only [Append.nextBudget,Budget.spend,Budget.left,Budget.replace,Debited,pos,more,
        ite_true,ite_false] at ih ⊢ <;> omega

end Theseus.Library.Mini.Copy

namespace Theseus.Library.Mini.Caller

theorem destruction_bill (b : Budget) (xs : List Item)
    (fit : b.destroyed+xs.length ≤ 2147483647) :
    counted b xs = {b with destroyed := b.destroyed+xs.length} := by
  unfold counted
  rw [← List.length_reverse] at fit ⊢
  generalize xs.reverse = list at *
  induction list generalizing b with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,List.foldl_cons] at fit ⊢
    have before : b.destroyed < 2147483647 := by omega
    rw [Budget.record, ite_eq_left before, ih _ (by simp only; omega)]
    simp only [Budget.mk.injEq]
    exact ⟨trivial,trivial,by omega⟩

end Theseus.Library.Mini.Caller

/-! The loop variant is the number of source elements still to be
copied. The budget schedule is checked along the same transitions as
the table and index updates. The exceptional exit owns just the prefix
that the temporary's destructor must release. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m mid : Memory} {s t : Site} {q u v : State} {j n d : Nat} {b c : Budget}
  {k : Code} {vs : Stack} {start nextState : Theseus.State}

theorem Run.lead (run : Run p nextState m s q t u j b k vs) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n,c,paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,progress,entry.trans tail⟩

theorem Run.cons (run : Run p nextState mid s q t v j (Append.nextBudget b) k vs)
    (f : Frame m s q t u j b) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (change : Progress m mid s q t u v j (Append.nextBudget b) 1 0) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n+1,c,.step ok available paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,Progress.prepend f change progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,Progress.prepend f change progress,entry.trans tail⟩

theorem traverse (link : p = App.program) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Run p (.live (test ++ k) vs m) m s q t u j b k vs := by
  generalize remain : q.size-u.size = n
  induction n generalizing m u b with
  | zero =>
    have done : u.size = q.size := Nat.le_antisymm f.bound (by omega)
    have guard := f.guard (p := p)
    rw [decide_eq_false (by omega : ¬u.size < q.size)] at guard
    exact ⟨m,u,0,b,.nil _,.inl ⟨done,f.initial,(guard _ _).trans (To.choose (b := false) rfl)⟩⟩
  | succ n ih =>
    have lt : u.size < q.size := by omega
    have guard := f.guard (p := p)
    rw [decide_eq_true lt] at guard
    have enter : To p (.live (test ++ k) vs m) (.live (.exec Source.copyStep :: again :: k) vs m) :=
      (guard _ _).trans (To.choose (b := true) rfl)
    obtain ⟨x,borrow⟩ : ∃ x, q.Borrow u.size x := ⟨_,List.getElem?_eq_getElem lt⟩
    have enough : m.blocks.size+8 ≤ 2^31 := by omega
    by_cases alloc : b.allocations = 0
    · exact (stop link f borrow (.allocation alloc) phase safe enough).lead enter
    by_cases copy : b.copies = 0
    · exact (stop link f borrow (.copy alloc copy) phase safe enough).lead enter
    obtain ⟨mid,change,body⟩ := step (vs := vs) link f borrow alloc copy phase (by omega)
    have rest := ih change.frame (by rw [change.effect.size,change.size];omega)
      (by rw [change.size];omega)
    exact rest.cons f alloc copy change (enter.trans body)

theorem loop (link : p = App.program) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Run p (.live (.exec Source.copyLoop :: k) vs m) m s q t u j b k vs :=
  (traverse link f phase safe room).lead (Segment.one rfl rfl)

/-! The credit counters determine the first refusal, independently
of element values. Negative counters disable their respective checks.
The attempt which runs out of copy credits has already paid for storage. -/
variable (link : p = App.program) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31)
include link f phase safe room

theorem copy_failure (alloc : b.allocations < 0) (budget : b.copies = n)
    (strict : u.size+n < q.size) :
    ∃ out v, Progress m out s q t u v j ⟨b.allocations,0,b.destroyed⟩ n 7 ∧
      To p (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock 72))) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,hd⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,_⟩ | ⟨_,d,code,c,stop,progress,run⟩
  · have := progress.size
    omega
  cases stop with
  | allocation => omega
  | copy _ zero =>
    have hit : count = n := by omega
    have same : paid.spend .allocation = ⟨b.allocations,0,b.destroyed⟩ := by
      rw [Budget.disabled (by change paid.allocations < 0; omega)]
      cases paid
      simp only [Budget.mk.injEq] at *
      omega
    rw [hit,same] at progress
    exact ⟨out,v,progress,run⟩

theorem allocation_failure (budget : b.allocations = n) (copies : b.copies < 0)
    (strict : u.size+n < q.size) :
    ∃ out v, Progress m out s q t u v j ⟨0,b.copies,b.destroyed⟩ n 2 ∧
      To p (.live (.exec Source.copyLoop :: k) vs m)
        (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock 71))) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,hd⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,_⟩ | ⟨_,d,code,c,stop,progress,run⟩
  · have := progress.size
    omega
  cases stop with
  | copy => omega
  | allocation zero =>
    have hit : count = n := by omega
    have same : paid = ⟨0,b.copies,b.destroyed⟩ := by
      cases paid
      simp only [Budget.mk.injEq] at *
      omega
    rw [hit,same] at progress
    exact ⟨out,v,progress,run⟩

theorem complete (a : b.allocations < 0 ∨ q.size-u.size ≤ b.allocations)
    (x : b.copies < 0 ∨ q.size-u.size ≤ b.copies) :
    ∃ out v c, Passed b (q.size-u.size) c ∧ Progress m out s q t u v j c (q.size-u.size) 0 ∧
      v.contents = q.contents ∧ To p (.live (.exec Source.copyLoop :: k) vs m) (.live k vs out) := by
  obtain ⟨out,v,count,paid,steps,final⟩ := loop (vs := vs) link f phase safe room
  obtain ⟨ha,hc,_⟩ := steps.balance
  unfold Debited at ha hc
  rcases final with ⟨done,progress,run⟩ | ⟨lt,d,code,c,stop,progress,_⟩
  · have size := progress.size
    have hit : count = q.size-u.size := by omega
    rw [hit] at steps progress
    refine ⟨out,v,paid,steps,progress,?_,run⟩
    rw [progress.frame.values,done,show q.size = q.contents.length by
      simp [State.size,State.contents,values],List.take_length]
  · have size := progress.size
    cases stop <;> omega

end Theseus.Library.Mini.Copy

/-! A scalar automatic object that exits before the next scheduled
destructor. Its complete storage is released without retaining a
secondary array view or a pending cleanup action. -/
namespace Theseus.Library.ScalarExit
open Logic

def SimpleAs (b : Block) (t : Ty) : Prop :=
  (b.storage = .auto ∧ b.whole = none ∧ b.elements = none ∧ b.pending = none ∧ b.fields = []) ∧
  b.ty = some t ∧ b.phase = .live ∧ b.owedAt = none

def Simple (b : Block) := SimpleAs b .int

variable {p : Program} {j : Nat} {b : Block} {m : Memory} {k : Code} {vs : Stack}

theorem destroy_typed {t : Ty} (scalar : Memory.scalarElement t = true)
    (simple : SimpleAs b t) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) := by
  obtain ⟨⟨auto,whole,elements,pending,fields⟩,kind,phase,owed⟩ := simple
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,present,whole,elements,pending,fields]
  refine To.step (u := .live (.destroyMembers (.loc ⟨j,0⟩) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc ⟨j,0⟩) k vs m] = _
    simp [autoDestroy,missingReplacement,present,owed,destroyObject,
      show "".isEmpty = true by rfl,Memory.implicitDestruction,Memory.storageAt,nz,
      phase,kind,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases t <;> first | rfl | cases scalar
  · simp [RollbackTrace.observe,present,show "".isEmpty = true by rfl]
  refine To.step (u := .live (.endObject (.loc ⟨j,0⟩) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc ⟨j,0⟩) m ++ k) vs m] = _
    simp [memberCode,Memory.memberActions,present,elements,fields,Memory.fieldActions]
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc ⟨j,0⟩))] = _
  simp [Memory.finishDestruction,present,auto,Memory.endRecord,Memory.expire,retire,Dynamic.released]

theorem destroy (simple : Simple b) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) :=
  destroy_typed (t := .int) rfl simple nz present

end Theseus.Library.ScalarExit

/-! The unnamed scalar action for the loop index precedes the
scheduled temporary destructor in the containing scope. Both holes
are skipped at the eventual scope exit. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {j i root : Nat} {k : Code} {vs : Stack}
  {sc : Scope} {rest : List Scope} {t : Site} {u : State}

theorem dropIndex (slot : Slot m ⟨j,0⟩ (index i) 0 .int .live (.num i)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) :=
  ScalarExit.destroy ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ slot.nz slot.present

theorem expire (scopes : m.scopes = sc :: rest) (owned : sc.owned = [j,root])
    (dead : m.blocks[j]? = some none) (gone : m.blocks[root]? = some none) :
    To p (.live (.expire :: k) vs m) (.live k vs ⟨m.blocks,rest⟩) := by
  have empty (bs : Array (Option Block)) (n r : Nat) (hole : bs[r]? = some none) :
      Memory.retire n bs r = bs := by cases n <;> simp [Memory.retire,hole]
  have leave : m.leave = ⟨m.blocks,rest⟩ := by
    simp [Memory.leave,scopes,owned,dead,gone,Memory.expire,empty _ _ _ dead,empty _ _ _ gone]
  rw [← leave]
  exact Segment.one rfl rfl

def ScopeOf (m : Memory) (t : Site) (j : Nat) :=
  ∃ sc rest, m.scopes = sc :: rest ∧ sc.owned = [j,t.root] ∧ sc.exits = [(dtorName,.loc t.loc)]

theorem ScopeOf.keep {out : Memory} (h : ScopeOf m t j) (scopes : out.scopes = m.scopes) :
    ScopeOf out t j := by
  obtain ⟨sc,rest,eq,more⟩ := h
  exact ⟨sc,rest,scopes.trans eq,more⟩

theorem actions_live {block : Block} (scope : ScopeOf m t j)
    (count : m.blocks[j]? = some (some block)) (live : block.phase = .live)
    (tmp : Ready m t u) (ne : j ≠ t.root) :
    m.actions = [("",.loc ⟨j,0⟩),(dtorName,.loc t.loc)] := by
  obtain ⟨sc,rest,eq,owned,exits⟩ := scope
  have obj : m.blocks[t.root]? = some (some (t.header .live)) := tmp.layout.vector.direct.present
  have first : (Value.loc t.loc == Value.loc ⟨j,0⟩) = false := by
    change (t.root == j && (0 : Nat) == 0) = false
    simp [Ne.symm ne]
  have active : (some (some block)).join.any (fun b => b.phase != .ended || b.owedAt.isSome) = true := by
    change (block.phase != .ended || block.owedAt.isSome) = true
    rw [live]
    rfl
  simp only [Memory.actions,eq,owned,exits,List.filter_cons,show t.loc.block = t.root from rfl,count,obj,active]
  change Memory.interleaveExits [j,t.root] [(dtorName,.loc t.loc)] = _
  have last : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change (t.root == t.root && (0 : Nat) == 0) = true
    simp
  simp [Memory.interleaveExits,first,last]

theorem actions (scope : ScopeOf m t j)
    (slot : Slot m ⟨j,0⟩ (index i) 0 .int .live (.num i))
    (tmp : Ready m t u) (ne : j ≠ t.root) :
    m.actions = [("",.loc ⟨j,0⟩),(dtorName,.loc t.loc)] :=
  actions_live scope slot.present rfl tmp ne

end Theseus.Library.Mini.Copy

namespace Theseus.Logic.Indexed.Automatic.Site
open Iris Iris.BI
def localInt (id loc : String) (z : Int) : Stmt :=
  .seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,loc⟩ z)]

def reservedInt (s : Site) : Block :=
  {storage := .auto, phase := .reserved, localDecl := some s.id, ty := some .int,
   size := 1, fill := .uninit, cells := ∅}

def liveInt (s : Site) (z : Int) : Block :=
  {s.reservedInt with phase := .live, cells := s.reservedInt.cells.insert 0 (.num z)}

variable {s : Site} {n : Nat} {loc : String} {z : Int} {p : Program} {γ : GName}

theorem declareInt (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (fits : Fits z) : Exec p (localInt s.id loc z) s.before (s.install (s.liveInt z)) := by
  intro k vs
  refine Arguments.seq.trans (Arguments.declLit (mid := s.install s.reservedInt) (a := s.addr) ?_ ?_)
  · have small : ¬2147483648 ≤ s.blocks.size := Nat.not_le_of_lt room
    simp [Memory.reserveLocal,Memory.reserve,before,small]
    rfl
  · rw [literal_int _ fits]
    simp [Memory.initScalar, Memory.element, Memory.storageAt, addr, nz, reservedInt,
      Bind.bind, Except.bind, Pure.pure, Except.pure, install, liveInt,
      Array.setIfInBounds, Array.set_push]

end Theseus.Logic.Indexed.Automatic.Site
