import Theseus.Library.Mini.GrowLast
import Theseus.Library.Mini.GrowInput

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

theorem last_failed (link : Header.Linked library p) (h : Ready m s q)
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
  have progress := f.advance effect List.take_length rfl rfl rfl (fun _ hit => .inl hit)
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

theorem last_success (link : Header.Linked library p) (h : Ready m s q)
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

theorem finish_prefix (link : Header.Linked library p) (h : Ready m s q)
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

theorem fill (link : Header.Linked library p) (h : Ready m s q)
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
