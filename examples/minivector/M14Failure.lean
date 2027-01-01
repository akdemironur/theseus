import M13Unwind

/-! Roll the copy failure all the way back to the caller. The original
blocks and item identities survive. The plan carries exactly the charges
and destructor records for the completed prefix. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {m mid out : Memory} {s : Site} {q v : State} {p : Program} {k rest : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} {n j d count : Nat} {last : Addr}
  {b c paid : Budget} {code : Int} {start : Theseus.State}

theorem refused_rollback (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    RolledBack m (refused m s q n last) q.plan 12 (m.blocks.size+11) 71 ∧
    Ready (refused m s q n last) s q ∧ PlanAt (refused m s q n last) q.plan b := by
  obtain ⟨sc,sz,error,holes,old,post,plan⟩ := refused_post h budget n last
  refine ⟨⟨⟨sc,sz,?_,fun j lt _ => old j lt,?_⟩,by omega,error⟩,post,plan⟩
  · exact fun j dead => (old j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi ne
    exact holes j lo (by omega)

theorem Dropped.rollback (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    let final := close m (afterScope (temp m s q n last) out)
    RolledBack m final q.plan (16+9*v.size+d) mid.blocks.size code ∧
    Ready final s q ∧ PlanAt final q.plan (counted b v.items) := by
  intro final
  have sz := a.size
  rw [temp_size] at sz
  have ret := gone.returning a h
  have cost : final.blocks.size = m.blocks.size+(16+9*v.size+d) := by
    rw [show final.blocks.size = out.blocks.size from close_size,gone.size]
    omega
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.plan.owns j) :
      final.blocks[j]? = m.blocks[j]? :=
    close_kept (s := s) (n := n) (last := last) lt
      (gone.earlier a (by rw [temp_size]; omega) no)
  have charged : PlanAt final q.plan (counted b v.items) :=
    close_plan (gone.budget.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime
      (fun _ lo _ hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))
  have old := h.replan charged.layout (fun _ hit lt => same _ lt (h.layout.external _ hit))
  refine ⟨⟨⟨rfl,cost,?_,same,?_⟩,by omega,?_⟩,old,charged⟩
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun pl => (h.occupied (.inr pl)).live dead)).trans dead
  · intro j lo hi ne
    rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
    · exact ret.dead lo lt
    exact ret.preserves (gone.holes a (by rw [temp_size]; exact ge)
      (by rwa [show final.blocks.size = out.blocks.size from close_size] at hi) ne)
  · exact (close_other (j := mid.blocks.size) (.inr (by omega))).trans gone.exception

theorem unwind (link : p = App.program) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Copy.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) b)
    (room : mid.blocks.size+1+2*v.size+2 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k)) (code : Int) :
    let ex := Catch.object mid.blocks.size
    let events := (temp m s q n last).f.site.entry :: releases v.items
    ∃ out, Segment p (.live (.propagate ex :: rest) vs (Copy.raised mid code))
        (.live (.propagate ex :: k) vs out) events ∧
      RolledBack m out q.plan (16+9*v.size+d) mid.blocks.size code ∧
      Ready out s q ∧ PlanAt out q.plan (counted b v.items) ∧ events.Nodup ∧
      (∀ j, v.owns (temp m s q n last).f.site j → out.blocks[j]? = some none) := by
  obtain ⟨out,run,gone⟩ := f.unwindFrom (vs := vs) link room target (a.scope rfl) code
  change Dropped (temp m s q n last) mid out s q v b code at gone
  obtain ⟨post,old,budget⟩ := gone.rollback a h
  have finish := gone.exit (p := p) (k := k) (vs := vs) a h
  exact ⟨_,by simpa using run.trans finish,post,old,budget,gone.once,
    fun j hit => (gone.returning a h).preserves (gone.effect.freed j hit)⟩

/-! The first refused charge fixes the failure code and the identity
of every completed object that will be destroyed. There can be no
unreported surviving allocation or repeated destructor event. -/
def Failure (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (k : Code) (vs : Stack) (count : Nat) :=
  ∃ (v : State) (out : Memory) (paid final : Budget) (d : Nat) (code : Int),
    v.size < count ∧ v.contents = q.contents.take v.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ Copy.Refused paid d code final ∧
    Segment p start (.live (.propagate (Catch.object (m.blocks.size+13+7*v.size+d)) :: k) vs out)
      (events m v.items) ∧
    RolledBack m out q.plan (16+9*v.size+d) (m.blocks.size+13+7*v.size+d) code ∧
    Ready out s q ∧ PlanAt out q.plan (counted final v.items) ∧ (events m v.items).Nodup ∧
    (∀ j, v.owns ⟨"d10",m.blocks.size+3⟩ j → out.blocks[j]? = some none) ∧
    Located (m.blocks.size + 13) v

theorem fail (link : p = App.program) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Copy.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) c)
    (charged : Copy.Passed (b.spend .allocation) v.size paid)
    (stop : Copy.Refused paid d code c) (strict : v.size < count)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k))
    (run : To p start (.live (.propagate (Catch.object mid.blocks.size) :: rest) vs
      (Copy.raised mid code))) : Failure p start m s q b k vs count := by
  have sz : mid.blocks.size = m.blocks.size+13+7*v.size+d := by
    rw [a.size,temp_size]
  have max : d ≤ 7 := by cases stop <;> decide
  have bound := f.bound
  obtain ⟨out,path,post,old,plan,unique,freed⟩ := unwind (vs := vs) link h a f (by omega) target code
  have name : (temp m s q n last).f.site = ⟨"d10",m.blocks.size+3⟩ := by
    simp [temp,Fresh.site]
  have whole := run.trans path
  rw [name,sz] at whole
  rw [name] at unique freed
  rw [sz] at post
  have locations := a.located
  rw [temp_size] at locations
  exact ⟨v,out,paid,c,d,code,strict,f.values,charged,stop,whole,post,old,plan,unique,freed,locations⟩

def Prefix (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Addr) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n last
  ∃ mid v c, Copy.Passed (b.spend .allocation) v.size c ∧
    v.size = q.size ∧ Frontier g mid v 0 ∧
    Copy.Frame mid s q g.f.site v (idx g) c ∧ To p start (.live (tail k) vs mid)

theorem attempt (link : p = App.program) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (pos : 0 < n) (le : n ≤ limit) (space : q.size ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    let initial := Theseus.State.live (.invoke i growName order :: k) stack m
    Prefix p initial m s q n last b k vs ∨ Failure p initial m s q b k vs q.size := by
  obtain ⟨mid,v,number,c,steps,final⟩ :=
    copy_prefix (i := i) link h budget legal ok pos le space hd ordinary safe (by omega)
  have hp := temp_plan (s := s) (q := q) (n := n) (last := last) budget
  rcases final with ⟨done,change,path⟩|⟨lt,d,code,final,stop,change,path⟩
  · have size : v.size = number := by simpa [Growth.state,State.size] using change.size
    rw [← size] at steps
    exact .inl ⟨mid,v,c,steps,done,Frontier.of_progress hp pos change rfl,change.frame,path⟩
  · have size : v.size = number := by simpa [Growth.state,State.size] using change.size
    rw [← size] at steps
    exact .inr (fail link h (Frontier.of_progress hp pos change rfl) change.frame steps stop
      lt room rfl path)

end Theseus.Library.Mini.Grow

/-! The optional final append dereferences the argument only when it
is non-null. The old vector has not yet been assigned, so the source
can be one of its elements. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def commitCode (k : Code) : Code :=
  .exec Source.growSelf :: .exec Source.growAssign :: .leave :: .endCall growName .void :: k

def lastCode (k : Code) : Code := .drop :: .leave :: commitCode k

def lastInvoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke (Source.info "72:26" .void) appendName [0,1] :: lastCode k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

variable {p : Program} {m mid : Memory} {s : Site} {q v : State} {n j : Nat} {last : Addr}
  {b : Budget} {k : Code} {vs : Stack} {x : Item}

theorem Frontier.pointer (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q)
    (rt : mid.constantFloor = none) :
    Slot mid ⟨m.blocks.size+2,0⟩ (Method.param ptrTy (.ptr last)) 0 ptrTy .live (.ptr last) :=
  (Grow.pointer (s := s) h.runtime).transport (a.older (j := m.blocks.size+2) h (by omega) (by omega)) rt

theorem Frontier.pointer_name (a : Frontier (temp m s q n last) mid v 0) :
    mid.lookup "d9" = .ok (.loc ⟨m.blocks.size+2,0⟩) := by
  simp only [Memory.lookup,a.scopes]
  rfl

theorem Frontier.test (a : Frontier (temp m s q n ⟨j,0⟩) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid)
      (.live (.choose Source.lastTest.info [.exec (.block [.eval Source.lastCall])] [.exec .skip] ::
        commitCode k) (boolean (j != 0) :: vs) mid) := by
  have reserved : mid.blocks[0]? = some none :=
    (a.original (Array.getElem?_eq_some_iff.mp guarded).choose
      (fun hit => (h.occupied (.inr hit)).live guarded)).trans guarded
  have left : Eval p (Source.readVar "72:9" "d9" ptrTy) mid (.ptr ⟨j,0⟩) mid :=
    eval_read (Eval.var a.pointer_name) (a.pointer h rt) (by intro bad; cases bad)
  have right : Eval p (Source.null "72:17" ptrTy) mid (.ptr .null) mid :=
    Eval.cast Eval.lit (by decide) rfl
  have guard : Eval p Source.lastTest mid (boolean (j != 0)) mid :=
    Eval.null_ne reserved rfl (fun _ _ => rfl) left right
  refine To.step (u := .live (.eval Source.lastTest :: .choose Source.lastTest.info
    [.exec (.block [.eval Source.lastCall])] [.exec .skip] :: commitCode k) vs mid) rfl rfl ?_
  exact guard _ _

theorem Frontier.skip (a : Frontier (temp m s q n .null) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid) (.live (commitCode k) vs mid) :=
  (a.test h guarded rt).trans ((To.choose (b := false) rfl).trans (Exec.skip _ _))

theorem Frontier.entry (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (input : Append.Input Tracked.Members m s q x) (rt : mid.constantFloor = none) :
    Tracked.Members mid.enter v.plan x ∧ Fits x.value ∧ ∀ j, x.owns j → ¬v.plan.owns j := by
  obtain ⟨source,fits,apart⟩ := Append.read_source h input
  rw [show v.plan = q.plan from a.shared]
  exact ⟨source.transport (fun j hit lt => a.original lt (apart j hit)) rt,fits,apart⟩

theorem Frontier.call {stop : Theseus.State}
    (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) b)
    (guarded : m.blocks[0]? = some none) (source : Tracked.Members mid.enter v.plan x)
    (ne : lastInvoke mid (temp m s q n x.loc).f.site x k vs ≠ stop)
    (run : To p (lastInvoke mid (temp m s q n x.loc).f.site x k vs) stop) :
    To p (.live (tail k) vs mid) stop := by
  obtain ⟨_,direct,_⟩ := source.root
  have nz : x.root ≠ 0 := direct.nz
  have test := a.test (p := p) (k := k) (vs := vs) h guarded f.original.runtime
  rw [bne_iff_ne.mpr nz] at test
  have left : Eval p (Source.tempAddress "72:26") mid.enter
      (.ptr (temp m s q n x.loc).f.site.loc) mid.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have pointer' := (a.pointer h f.original.runtime).transport (out := mid.enter) rfl f.original.runtime
  have right : Eval p (Source.deref "72:37" trackedTy (Source.readVar "72:38" "d9" ptrTy))
      mid.enter (.loc x.loc) mid.enter :=
    Eval.dereference (eval_read (Eval.var (by exact a.pointer_name)) pointer'
      (by intro bad; cases bad)) direct.designate
  refine test.trans ((To.choose (b := true) rfl).trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.lastCall :: lastCode k) vs mid.enter) rfl rfl ?_
  exact Segment.call2 run ne left right

end Theseus.Library.Mini.Grow

/-! A null final argument requests a reservation. A non-null argument
adds one element and may borrow the original vector itself. -/
namespace Theseus.Library.Mini.Grow

def arg : Option Item → Addr
  | none => .null
  | some x => x.loc

def Input (borrow : Append.SourceView) (m : Memory) (s : Site) (q : State) : Option Item → Prop
  | none => True
  | some x => Append.Input borrow m s q x

def desired (q : State) (last : Option Item) := q.contents ++ values last.toList
def count (q : State) (last : Option Item) := q.size + last.toList.length

theorem count_le (q : State) (last : Option Item) : q.size ≤ count q last :=
  Nat.le_add_right _ _

theorem count_max (q : State) (last : Option Item) : count q last ≤ q.size+1 := by
  cases last <;> simp [count]

end Theseus.Library.Mini.Grow

/-! A refused final append happens after the whole source was copied.
The original is still owned. Unwind the inner block first and then
reuse exactly the prefix destructor and caller rollback proof. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State} {g : Growth}
  {n d : Nat} {b c paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {code : Int} {start : Theseus.State}

theorem Frontier.refused (a : Frontier g mid v 0) (step : Changes mid out d v.plan.owns) :
    Frontier g out v d :=
  Prefix.Frontier.refused a step

theorem last_failed (link : p = App.program) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
    (guarded : m.blocks[0]? = some none) (input : Append.Input Tracked.Members m s q x)
    (steps : Copy.Passed (b.spend .allocation) v.size paid)
    (stop : Copy.Refused paid d code c) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) (toLast : To p start (.live (tail k) vs mid)) :
    Failure p start m s q b k vs (q.size+1) := by
  let g := temp m s q n x.loc
  have size := a.size
  rw [temp_size] at size
  have bound := f.bound
  have enough : mid.enter.blocks.size+8 ≤ 2^31 := by change mid.blocks.size+8 ≤ _; omega
  have phase : Object.Ordinary (lastCode k) := fun _ _ => ordinary _ _
  obtain ⟨source,_,apart⟩ := a.entry h input f.original.runtime
  have abort : Append.unwind p (lastInvoke mid g.f.site x k vs) mid.enter g.f.site v c d code
      (lastCode k) vs := by
    cases stop with
    | allocation zero =>
      exact Append.denied (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered source rfl phase zero (by omega) (safe _)
    | copy ok zero =>
      exact Append.failed (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered source apart rfl phase f.legal ok zero enough (safe _)
  obtain ⟨endMem,throwing,change,after,budget⟩ := abort
  let out : Memory := ⟨endMem.blocks,mid.scopes⟩
  let ex := Catch.object endMem.blocks.size
  let raised := Copy.raised endMem code
  have evals := a.call h f guarded source (by intro eq; cases eq) throwing
  have actions : raised.actions = [] := by
    simp only [raised,Copy.raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Copy.raised out code := by
    simp only [Memory.leave,raised,Copy.raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate ex :: lastCode k) vs raised)
      (.live (.propagate (Catch.object out.blocks.size) :: commitCode k) vs
        (Copy.raised out code)) := by
    rw [← leave]
    exact Arguments.propagate rfl actions
  have restricted : Changes mid out d v.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have post : PlanAt out q.plan c := by rw [← f.shared]; exact budget.leaveBlock f.original.runtime
  have effect : Added mid out (7*0+d) (Copy.writes g.f.site v (idx g)) (inside v.items) := by
    rw [Nat.mul_zero,Nat.zero_add]
    exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit)))
  have slot : Slot out ⟨idx g,0⟩ (Copy.index v.size) 0 .int .live (.num v.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress := f.advance effect List.take_length rfl rfl rfl (fun _ hit => .inl hit) (fun _ _ h => h)
    (after.leaveBlock f.original.runtime) post (stop.legal f.legal) f.shared f.bound f.values slot
  exact fail link h (a.refused restricted) progress.frame steps stop (by omega) room rfl
    ((toLast.trans evals).trans finished)

/-! Success of the optional final append extends the temporary by one
fresh object and leaves the already completed source traversal unchanged. -/
structure Pending (g : Growth) (mid : Memory) (v : State) (b : Budget) (i : Nat) : Prop where
  frontier : Frontier g mid v 0
  tmp : Ready mid g.f.site v
  plan : PlanAt mid g.r b
  legal : b.Legal
  slot : Slot mid ⟨idx g,0⟩ (Copy.index i) 0 .int .live (.num i)

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State} {g : Growth}
  {n : Nat} {b paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {last : Addr} {start : Theseus.State}

theorem Frontier.pushed (a : Frontier g mid v 0)
    (step : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns) :
    Frontier g out (v.push (Append.nextItem mid x)) 0 :=
  Prefix.Frontier.pushed a step

theorem last_success (link : p = App.program) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Copy.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
    (guarded : m.blocks[0]? = some none) (input : Append.Input Tracked.Members m s q x)
    (ok : paid.allocations ≠ 0) (available : paid.copies ≠ 0)
    (eq : v.size = q.size) (space : q.size+1 ≤ n)
    (ordinary : Object.Ordinary k) (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    ∃ out, To p (.live (tail k) vs mid) (.live (commitCode k) vs out) ∧
      Pending (temp m s q n x.loc) out (v.push (Append.nextItem mid x))
        (Append.nextBudget paid) q.size := by
  let g := temp m s q n x.loc
  have size := a.size
  rw [temp_size] at size
  have enough : mid.enter.blocks.size+7 ≤ 2^31 := by change mid.blocks.size+7 ≤ _; omega
  have phase : Object.Ordinary (lastCode k) := fun _ _ => ordinary _ _
  obtain ⟨source,fits,apart⟩ := a.entry h input f.original.runtime
  have spare : v.size < v.cap := by rw [eq,a.cap]; exact space
  obtain ⟨next,run,step,now,charge⟩ := Append.success (i := Source.info "72:26" .void)
    (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs) (vs := vs)
    link f.tmp.enter f.entered source apart rfl phase f.legal ok available spare fits enough
  let out : Memory := ⟨next.blocks,mid.scopes⟩
  have evals := a.call h f guarded source (by intro h; cases h) run
  have actions : next.actions = [] := by
    simp only [Memory.actions,step.scopes,Memory.enter]
    rfl
  have leave : next.leave = out := by
    simp only [Memory.leave,step.scopes,Memory.enter]
    rfl
  have effect : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns :=
    ⟨rfl,step.size,step.dead,step.same,step.holes⟩
  refine ⟨out,evals.trans ?_,a.pushed effect,now.leaveBlock f.original.runtime,?_,
    (f.legal.spend _).spend _,?_⟩
  · refine To.step (u := .live (.leave :: commitCode k) vs next) rfl rfl ?_
    rw [← leave]
    exact To.leave actions
  · rw [← a.shared]; exact charge.leaveBlock f.original.runtime
  · rw [← eq]
    exact f.slot.transport (effect.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      f.disjoint) f.original.runtime

/-! Before the assignment every desired value has been copied, or
every new lifetime has ended apart from the exception. -/
def Filled (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n (arg last)
  ∃ (mid : Memory) (v : State) (paid : Budget), Pending g mid v paid q.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ v.size = count q last ∧
    v.contents = desired q last ∧ To p start (.live (commitCode k) vs mid)

variable {m : Memory} {s : Site} {q : State} {p : Program} {k : Code} {vs stack : Stack}
  {i : Info} {order : List Nat} {n : Nat} {last : Option Item} {b : Budget} {start : Theseus.State}

theorem finish_prefix (link : p = App.program) (h : Ready m s q)
    (prefix' : Prefix p start m s q n (arg last) b k vs)
    (guarded : m.blocks[0]? = some none) (input : Input Tracked.Members m s q last)
    (space : count q last ≤ n) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    Filled p start m s q n last b k vs ∨ Failure p start m s q b k vs (count q last) := by
  obtain ⟨mid,v,paid,steps,eq,a,f,path⟩ := prefix'
  have contents : v.contents = q.contents := by
    rw [f.values,eq,show q.size = q.contents.length by simp [State.size,State.contents,values],
      List.take_length]
  cases last with
  | none =>
    refine .inl ⟨mid,v,paid,⟨a,f.tmp,f.plan,f.legal,?_⟩,steps,eq,?_,
      path.trans (a.skip h guarded f.original.runtime)⟩
    · rw [← eq]; exact f.slot
    · simp [desired,values,contents]
  | some x =>
    by_cases alloc : paid.allocations = 0
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.allocation alloc)
        ordinary safe room path)
    by_cases copies : paid.copies = 0
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.copy alloc copies)
        ordinary safe room path)
    obtain ⟨out,run,done⟩ := last_success (x := x) (vs := vs) link h a f guarded input
      alloc copies eq space ordinary room
    refine .inl ⟨out,v.push (Append.nextItem mid x),_,done,?_,?_,?_,path.trans run⟩
    · rw [State.push_size]
      exact steps.snoc alloc copies
    · rw [State.push_size,eq]; rfl
    · rw [desired,← contents]
      simp [State.push,State.contents,values,Append.nextItem]

theorem fill (link : p = App.program) (h : Ready m s q)
    (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (guarded : m.blocks[0]? = some none) (input : Input Tracked.Members m s q last)
    (pos : 0 < n) (le : n ≤ limit) (space : count q last ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    let initial := Theseus.State.live (.invoke i growName order :: k) stack m
    Filled p initial m s q n last b k vs ∨ Failure p initial m s q b k vs (count q last) := by
  rcases attempt (i := i) link h budget legal ok pos le (Nat.le_trans (count_le _ _) space)
    hd ordinary safe room with success|failure
  · exact finish_prefix link h success guarded input space ordinary safe room
  obtain ⟨v,out,paid,final,d,code,lt,rest⟩ := failure
  exact .inr ⟨v,out,paid,final,d,code,Nat.lt_of_lt_of_le lt (count_le _ _),rest⟩

end Theseus.Library.Mini.Grow
