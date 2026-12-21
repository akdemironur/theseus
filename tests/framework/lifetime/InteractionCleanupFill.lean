import InteractionCleanup
import InteractionLoop

/-! Supply a cleanup proof at each real exception cursor. The two
    cursors have different pending code, and both must unwind through
    the temporary's scope before crossing the method boundary. -/
namespace GrowthReplay.InteractionCleanup
open Theseus Library Library.Mini Mini.Grow Logic Logic.Indexed Applications.Rebuild
variable {p : Program} {m mid : Memory} {s : Site} {q v : Mini.State} {b c paid : Budget}
  {k rest : Code} {vs : Stack} {start : Theseus.State} {n d : Nat} {code : Int}

theorem recover {last : Addr} {total : Nat} (cleanup : Retire p) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Scan.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) c)
    (bill : Copy.Passed (b.spend .allocation) v.size paid) (stop : Copy.Refused paid d code c)
    (short : v.size < total) (room : m.blocks.size+9*q.size+23 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k))
    (run : To p start (.live (.propagate (Catch.object mid.blocks.size) :: rest) vs
      (Scan.raised mid code))) : Failure p start m s q b k vs total := by
  have size : mid.blocks.size = m.blocks.size+13+7*v.size+d := by rw [a.size,temp_size]
  have max : d ≤ 7 := by cases stop <;> decide
  have bound := f.bound
  obtain ⟨out,path,gone,_,_,_⟩ :=
    unwind (vs:=vs) cleanup f (by omega) target (a.scope rfl) code
  change Dropped (temp m s q n last) mid out s q v c code at gone
  obtain ⟨change,after,plan⟩ := gone.rollback a h
  have word := run.trans (path.trans (gone.exit (k:=k) a h))
  rw [List.append_nil] at word
  have once := gone.once
  have dead (r) (hit : v.owns (temp m s q n last).f.site r) :=
    (gone.returning a h).preserves (gone.effect.freed r hit)
  rw [temporary_site] at word once dead
  rw [size] at word change
  exact ⟨v,_,paid,c,d,code,short,f.values,bill,stop,word,change,after,plan,once,dead⟩

/-- The last append may borrow a live item of the old vector. Reuse the
    instructions of Rebuild.last_failed up to the inner leave. Its final
    call to Rebuild.fail would fix the destructor choice prematurely. -/
theorem refuseLast {x : Item} (link : Header.Linked library p) (cleanup : Retire p)
    (h : Ready m s q) (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Scan.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
    (guarded : m.blocks[0]? = some none) (source : Append.Input Tracked.Members m s q x)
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
  obtain ⟨src,_,apart⟩ := a.entry h source f.original.runtime
  have abort : Append.unwind p (lastInvoke mid g.f.site x k vs) mid.enter g.f.site v c d code
      (lastCode k) vs := by
    cases stop with
    | allocation zero =>
      exact Append.denied (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered src rfl phase zero (by omega) (safe _)
    | copy ok zero =>
      exact Append.failed (order := [0,1]) (stack := .loc x.loc :: .ptr g.f.site.loc :: vs)
        link f.tmp.enter f.entered src apart rfl phase f.legal ok zero enough (safe _)
  obtain ⟨endMem,throwing,change,after,budget⟩ := abort
  let out : Memory := ⟨endMem.blocks,mid.scopes⟩
  let raised := Scan.raised endMem code
  have evals := a.call h f guarded src (by intro eq; cases eq) throwing
  have actions : raised.actions = [] := by
    simp only [raised,Scan.raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Scan.raised out code := by
    simp only [Memory.leave,raised,Scan.raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate (Catch.object endMem.blocks.size) :: lastCode k) vs raised)
      (.live (.propagate (Catch.object out.blocks.size) :: commitCode k) vs
        (Scan.raised out code)) := by
    rw [← leave]
    exact Arguments.propagate rfl actions
  have restricted : Changes mid out d v.plan.owns :=
    ⟨rfl,change.size,change.retired,change.dead,change.shape,change.same⟩
  have post : PlanAt out q.plan c := by rw [← f.shared]; exact budget.leaveBlock f.original.runtime
  have effect : Added mid out (7*0+d) (Scan.writes g.f.site v (idx g)) (inside v.items) := by
    rw [Nat.mul_zero,Nat.zero_add]
    exact Added.changes (restricted.widen (fun _ hit => .inl (.inr hit)))
  have slot : Slot out ⟨idx g,0⟩ (Scan.index v.size) 0 .int .live (.num v.size) :=
    f.slot.transport (restricted.same _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose
      (fun hit => f.disjoint (.inr hit))) f.original.runtime
  have progress := f.advance effect List.take_length rfl rfl rfl (fun _ hit => .inl hit)
    (after.leaveBlock f.original.runtime) post (Scan.refusal_legal stop f.legal) f.shared f.bound f.values slot
  exact recover cleanup h (a.refused restricted) progress.frame steps stop (by omega) room rfl
    ((toLast.trans evals).trans finished)

theorem fill {i : Info} {order : List Nat} {stack : Stack} {last : Option Item}
    (link : Header.Linked library p) (copy : InteractionLoop.CopyPrefix p) (cleanup : Retire p)
    (h : Ready m s q) (budget : PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (guarded : m.blocks[0]? = some none) (source : Input Tracked.Members m s q last)
    (pos : 0 < n) (le : n ≤ limit) (space : count q last ≤ n)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+23 ≤ 2^31) :
    let initial := Theseus.State.live (.invoke i growName order :: k) stack m
    Filled p initial m s q n last b k vs ∨ Failure p initial m s q b k vs (count q last) := by
  have lower := count_le q last
  obtain ⟨mid,v,number,paid,steps,final⟩ :=
    copy (i:=i) h budget legal ok pos le (Nat.le_trans lower space) hd ordinary safe (by omega)
  have hp := temp_plan (s:=s) (q:=q) (n:=n) (last:=arg last) budget
  rcases final with ⟨eq,change,path⟩|⟨lt,d,code,c,stop,change,path⟩
  · have size : v.size = number := by simpa [Growth.state,Mini.State.size] using change.size
    rw [← size] at steps
    have f := change.frame
    have a := Frontier.of_progress hp pos change rfl
    have contents : v.contents = q.contents := by
      rw [f.values,eq,show q.size = q.contents.length by simp [Mini.State.size,Mini.State.contents,values],
        List.take_length]
    cases last with
    | none =>
      refine .inl ⟨mid,v,paid,⟨a,f.tmp,f.plan,f.legal,?_⟩,steps,eq,?_,
        path.trans (a.skip h guarded f.original.runtime)⟩
      · rw [← eq]; exact f.slot
      · simp [desired,values,contents]
    | some x =>
      by_cases alloc : paid.allocations = 0
      · exact .inr (refuseLast (x:=x) link cleanup h a f guarded source steps (.allocation alloc)
          ordinary safe room path)
      by_cases copies : paid.copies = 0
      · exact .inr (refuseLast (x:=x) link cleanup h a f guarded source steps (.copy alloc copies)
          ordinary safe room path)
      obtain ⟨out,run,done⟩ := last_success (x:=x) (vs:=vs) link h a f guarded source
        alloc copies eq space ordinary room
      refine .inl ⟨out,v.push (Append.nextItem mid x),_,done,?_,?_,?_,path.trans run⟩
      · rw [Mini.State.push_size]
        exact Scan.paid_snoc steps alloc copies
      · rw [Mini.State.push_size,eq]; rfl
      · rw [desired,← contents]
        simp [Mini.State.push,Mini.State.contents,values,Append.nextItem]
  · have size : v.size = number := by simpa [Growth.state,Mini.State.size] using change.size
    rw [← size] at steps
    exact .inr (recover cleanup h (Frontier.of_progress hp pos change rfl) change.frame steps stop
      (Nat.lt_of_lt_of_le lt lower) room rfl path)

#print axioms recover
#print axioms refuseLast
#print axioms fill
end GrowthReplay.InteractionCleanup
