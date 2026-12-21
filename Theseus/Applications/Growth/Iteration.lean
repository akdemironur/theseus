import Theseus.Framework.Branches
import Theseus.Applications.Growth.Invariant

/-! One checked iteration at the imported cursor. The source argument
is a live borrow. Only successful calls can reach the index increment. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Mini.Copy

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def tail (k : Code) : Code := .drop :: .exec Syntax.bump :: .leave :: again :: k

def invoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke Syntax.append.info appendName [0,1] :: tail k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

theorem Frame.test (f : Frame m s q t u j b) :
    Eval p Syntax.condition m (boolean (decide (0 < q.size - u.size))) m := by
  have bound : decide (0 < q.size - u.size) = decide ((u.size : Int) < q.size) := by
    simp [Nat.sub_pos_iff_lt]
  have left : Eval p Syntax.index m (.num u.size) m :=
    eval_read (Eval.var f.cursor) f.slot (by intro bad; cases bad)
  have right : Eval p Syntax.limit m (.num q.size) m :=
    (f.context.inside f.original.vector).loadCount (cpp_position% Syntax.limit)
  rw [bound]
  exact Eval.binary left right rfl rfl rfl rfl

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
    To p (.live (.exec Syntax.body :: again :: k) vs m) stop := by
  have left : Eval p Syntax.destination m.enter (.ptr t.loc) m.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have idx : Eval p Syntax.position m.enter (.num u.size) m.enter :=
    eval_read (Eval.var (by exact f.cursor))
      (f.slot.transport (out := m.enter) rfl f.original.runtime) (by intro h; cases h)
  have right : Eval p Syntax.arg m.enter (.loc x.loc) m.enter :=
    Eval.cast ((f.context.enter.inside f.original.enter.vector).element
      f.original.enter borrow (cpp_position% Syntax.element) (cpp_position% Syntax.subscript) idx) (by decide) rfl
  exact Framework.Branch.braced (ss:=[Syntax.bump]) (i:=Syntax.append.info)
    (fn:=appendName) (k:=again :: k) (vs:=vs) left right run ne

theorem Frame.disjoint (f : Frame m s q t u j b) : ¬u.touches t j := f.outside.2

theorem Frame.more (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) : u.size < u.cap :=
  Nat.lt_of_lt_of_le borrow.within f.space

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j d : Nat} {b c : Budget}
  {x : Item} {k : Code} {vs : Stack} {code : Int}

theorem refusal_legal (h : Refused b d code c) (ok : b.Legal) : c.Legal := by
  cases h with
  | allocation => exact ok
  | copy => exact ok.spend _

/-- A failed append leaves the prefix and cursor intact in both the loop
and the optional final append. Each site supplies its own unwind target. -/
theorem leaveFailure {mid : Memory} {rest : Code} (f : Frame m s q t u j b)
    (stop : Refused b d code c) (change : Changes m.enter mid d u.plan.owns)
    (after : Ready mid t u) (paid : PlanAt mid u.plan c)
    (next : nextUnwind (Catch.object mid.blocks.size) k = .cleanup [.leave] rest) :
    let out : Memory := ⟨mid.blocks,m.scopes⟩
    let ex := Catch.object mid.blocks.size
    let err := Dynamic.Rollback.errorBlock code
    Changes m out d u.plan.owns ∧ Progress m out s q t u u j c 0 d ∧
      To p (.live (.propagate ex :: k) vs (Dynamic.install mid err))
        (.live (.propagate ex :: rest) vs (Dynamic.install out err)) := by
  intro out ex err
  have restricted : Changes m out d u.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have after' : Ready out t u := after.leaveBlock f.original.runtime
  have plan : PlanAt out q.plan c := by rw [← f.shared]; exact paid.leaveBlock f.original.runtime
  have slot : Slot out ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress : Progress m out s q t u u j c 0 d :=
    f.advance (by rw [Nat.mul_zero,Nat.zero_add]; exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit))))
      List.take_length rfl rfl rfl (fun _ hit => .inl hit) after' plan (refusal_legal stop f.legal)
      f.shared f.bound f.values slot
  refine ⟨restricted,progress,?_⟩
  obtain ⟨blocks,scopes⟩ := mid
  have eq : scopes = m.enter.scopes := change.scopes
  subst scopes
  exact Arguments.propagate next rfl

theorem refusal (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (stop : Refused b d code c)
    (run : Append.unwind p (invoke m t x k vs) m.enter t u c d code (tail k) vs) :
    Run p (.live (.exec Syntax.body :: again :: k) vs m) m s q t u j b k vs := by
  obtain ⟨mid,thrown,change,after,paid⟩ := run
  have full := call f borrow (by intro eq; cases eq) thrown
  obtain ⟨_,progress,finished⟩ := leaveFailure (p := p) (vs := vs) (k := tail k)
    (rest := again :: k) f stop change after paid rfl
  exact ⟨_,u,0,b,.nil _,.inr ⟨borrow.within,d,code,c,stop,progress,full.trans finished⟩⟩

theorem stop (link : Header.Linked library p) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (halt : Refused b d code c)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 8 ≤ 2^31) :
    Run p (.live (.exec Syntax.body :: again :: k) vs m) m s q t u j b k vs := by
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

variable {p : Program} {m mid : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def next (m : Memory) (j i : Nat) := put m ⟨j,0⟩ (index i) (.num (i+1 : Nat))

theorem increment (slot : Slot mid ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size))
    (name : mid.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩)) (room : u.size < limit) :
    Exec p Syntax.bump mid (next mid j u.size) := by
  have fits : Fits ((u.size : Int)+1) := by unfold Fits; unfold limit at room; omega
  have one : Eval p Syntax.rhs mid (.num 1) mid := Eval.lit
  have left : Eval p Syntax.lhs mid (.loc ⟨j,0⟩) mid := Eval.var name
  have step := eval_increase (i := Syntax.update.info) rfl one left slot fits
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
    Exec p Syntax.bump mid out := by
  have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
  have slot := f.slot.transport (out := mid) (change.same _ lt f.disjoint) ready.runtime
  have effect : Changes mid (next mid j u.size) 0 (j = ·) :=
    Changes.write slot _ rfl
  have outside : ¬ (u.push (Append.nextItem m x)).touches t j := by
    rw [Mini.State.touches_push]
    exact not_or_intro f.disjoint (by simp only [Append.nextItem,Item.owns];omega)
  have name : mid.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩) := by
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

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

theorem extend (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) :
    (u.push (Append.nextItem m x)).contents =
      q.contents.take (u.push (Append.nextItem m x)).size := by
  rw [Mini.State.push_size,List.take_add_one,← f.values]
  have atIndex : q.contents[u.size]? = some x.value := by
    simp only [Mini.State.contents,values,List.getElem?_map,show q.items[u.size]? = some x from borrow]
    rfl
  rw [atIndex]
  simp [Mini.State.push,Mini.State.contents,values,Append.nextItem]

theorem step (link : Header.Linked library p) (f : Frame m s q t u j b)
    (borrow : q.Borrow u.size x) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (phase : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    ∃ out, Progress m out s q t u (u.push (Append.nextItem m x)) j (Append.nextBudget b) 1 0 ∧
      To p (.live (.exec Syntax.body :: again :: k) vs m)
        (.live (test ++ k) vs out) := by
  obtain ⟨source,fits,apart⟩ := f.entry borrow
  have ordinary : Object.Ordinary (tail k) := fun m v => phase m v
  obtain ⟨mid,run,effect,ready,paid⟩ := Append.success (i := Syntax.append.info)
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
    exact diff.holes r lo hi (fun own => free (Mini.State.inside_push.mpr (.inr own)))
  refine ⟨out,?_,full.trans ?_⟩
  · refine f.advance delta ?_ (Mini.State.push_size _ _) rfl rfl ?_
      (after.leaveBlock f.original.runtime) (afterPlan.leaveBlock f.original.runtime)
      ((f.legal.spend _).spend _) f.shared ?_ (extend f borrow) ?_
    · simp [Mini.State.push,Mini.State.size]
    · intro r hit
      rcases Mini.State.inside_push.mp hit with old|new
      · exact .inl old
      · simp only [Append.nextItem,Item.owns] at new
        exact .inr (by omega)
    · rw [Mini.State.push_size]
      exact borrow.within
    · rw [Mini.State.push_size]
      exact slot.transport rfl f.original.runtime
  exact To.step (u := .live (.exec Syntax.bump :: .leave :: again :: k) vs mid)
    rfl rfl ((add _ _).trans (leave diff.scopes))

end Theseus.Applications.Rebuild.Scan
