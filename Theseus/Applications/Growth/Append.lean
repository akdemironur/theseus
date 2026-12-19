import Theseus.Applications.Growth.Rollback
import Theseus.Logic.PointerTest
import Theseus.Framework.Branches

/-! The optional source may be one of the original elements.
Use it only before publication and keep it unchanged on either refusal. -/
namespace Theseus.Applications.Rebuild
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed

def commitCode (k : Code) : Code :=
  .exec Syntax.bindSelf :: .exec Syntax.move :: .leave :: .endCall growName .void :: k

def lastCode (k : Code) : Code := .drop :: .leave :: commitCode k

def lastInvoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke Syntax.extra.info appendName [0,1] :: lastCode k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

variable {p : Program} {m mid : Memory} {s : Site} {q v : Mini.State} {n j : Nat} {last : Addr}
  {b : Budget} {k : Code} {vs : Stack} {x : Item}

theorem Frontier.pointer (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q)
    (rt : mid.constantFloor = none) :
    Slot mid ⟨m.blocks.size+2,0⟩ (Method.param ptrTy (.ptr last)) 0 ptrTy .live (.ptr last) :=
  (Rebuild.pointer (s := s) h.runtime).transport (a.older (j := m.blocks.size+2) h (by omega) (by omega)) rt

theorem Frontier.pointer_name (a : Frontier (temp m s q n last) mid v 0) :
    mid.lookup Syntax.tailArg.id = .ok (.loc ⟨m.blocks.size+2,0⟩) := by
  simp only [Memory.lookup,a.scopes]
  rfl

theorem Frontier.test (a : Frontier (temp m s q n ⟨j,0⟩) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid)
      (.live (.exec (if j != 0 then .block [.eval Syntax.extra] else .skip)
        :: commitCode k) vs mid) := by
  have reserved : mid.blocks[0]? = some none :=
    (a.original (Array.getElem?_eq_some_iff.mp guarded).choose
      (fun hit => (h.occupied (.inr hit)).live guarded)).trans guarded
  have left : Eval p Syntax.last mid (.ptr ⟨j,0⟩) mid :=
    eval_read (Eval.var a.pointer_name) (a.pointer h rt) (by intro bad; cases bad)
  have right : Eval p Syntax.null mid (.ptr .null) mid :=
    Eval.cast Eval.lit (by decide) rfl
  have guard : Eval p Syntax.present mid (boolean (j != 0)) mid :=
    Eval.null_ne reserved rfl (fun _ _ => rfl) left right
  exact Framework.Branch.select (yes:=.block [.eval Syntax.extra]) (no:=.skip) guard

theorem Frontier.skip (a : Frontier (temp m s q n .null) mid v 0) (h : Ready m s q)
    (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
    To p (.live (tail k) vs mid) (.live (commitCode k) vs mid) :=
  (a.test h guarded rt).trans (Exec.skip _ _)

theorem Frontier.entry (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (input : Append.Input Tracked.Members m s q x) (rt : mid.constantFloor = none) :
    Tracked.Members mid.enter v.plan x ∧ Fits x.value ∧ ∀ j, x.owns j → ¬v.plan.owns j := by
  obtain ⟨source,fits,apart⟩ := Append.read_source h input
  rw [show v.plan = q.plan from a.shared]
  exact ⟨source.transport (fun j hit lt => a.original lt (apart j hit)) rt,fits,apart⟩

theorem Frontier.call {stop : Theseus.State}
    (a : Frontier (temp m s q n x.loc) mid v 0) (h : Ready m s q)
    (f : Scan.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) b)
    (guarded : m.blocks[0]? = some none) (source : Tracked.Members mid.enter v.plan x)
    (ne : lastInvoke mid (temp m s q n x.loc).f.site x k vs ≠ stop)
    (run : To p (lastInvoke mid (temp m s q n x.loc).f.site x k vs) stop) :
    To p (.live (tail k) vs mid) stop := by
  obtain ⟨_,direct,_⟩ := source.root
  have nz : x.root ≠ 0 := direct.nz
  have test := a.test (p := p) (k := k) (vs := vs) h guarded f.original.runtime
  rw [bne_iff_ne.mpr nz] at test
  have left : Eval p Syntax.extraDest mid.enter
      (.ptr (temp m s q n x.loc).f.site.loc) mid.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have pointer' := (a.pointer h f.original.runtime).transport (out := mid.enter) rfl f.original.runtime
  have right : Eval p Syntax.extraArg
      mid.enter (.loc x.loc) mid.enter :=
    Eval.dereference (eval_read (Eval.var (by exact a.pointer_name)) pointer'
      (by intro bad; cases bad)) direct.designate
  exact test.trans (Framework.Branch.braced (ss:=[]) (i:=Syntax.extra.info)
    (fn:=appendName) (k:=commitCode k) (vs:=vs) left right run ne)

variable {p : Program} {m mid out : Memory} {s : Site} {q v : Mini.State} {g : Growth}
  {n d : Nat} {b c paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {code : Int} {start : Theseus.State}

theorem Frontier.refused (a : Frontier g mid v 0) (step : Changes mid out d v.plan.owns) :
    Frontier g out v d := by
  have sz := a.size
  have low := a.lower
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,sz,Nat.add_zero],a.shared,a.cap,a.table,
    ?_,a.fresh,a.outside,?_⟩
  · exact fun j lt no => (step.same j (by omega) (fun hit => no (a.shared ▸ hit))).trans
      (a.old j lt no)
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne free)
  · exact step.retired j ge hi

theorem last_failed (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Scan.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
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
  let raised := Scan.raised endMem code
  have evals := a.call h f guarded source (by intro eq; cases eq) throwing
  have actions : raised.actions = [] := by
    simp only [raised,Scan.raised,Dynamic.install,Memory.actions,change.scopes,Memory.enter]
    rfl
  have leave : raised.leave = Scan.raised out code := by
    simp only [Memory.leave,raised,Scan.raised,Dynamic.install,change.scopes,Memory.enter]
    rfl
  have finished : To p (.live (.propagate ex :: lastCode k) vs raised)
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
  exact fail link h (a.refused restricted) progress.frame steps stop (by omega) room rfl
    ((toLast.trans evals).trans finished)

structure Pending (g : Growth) (mid : Memory) (v : Mini.State) (b : Budget) (i : Nat) : Prop where
  frontier : Frontier g mid v 0
  tmp : Ready mid g.f.site v
  plan : PlanAt mid g.r b
  legal : b.Legal
  slot : Slot mid ⟨idx g,0⟩ (Scan.index i) 0 .int .live (.num i)

variable {p : Program} {m mid out : Memory} {s : Site} {q v : Mini.State} {g : Growth}
  {n : Nat} {b paid : Budget} {k : Code} {vs : Stack} {x : Item}
  {last : Addr} {start : Theseus.State}

theorem Frontier.pushed (a : Frontier g mid v 0)
    (step : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns) :
    Frontier g out (v.push (Append.nextItem mid x)) 0 := by
  have low := a.lower
  have new (j : Nat) (hit : (Append.nextItem mid x).owns j) : mid.blocks.size ≤ j := by
    simp only [Append.nextItem,Item.owns] at hit
    omega
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,a.size,Mini.State.push_size]; omega,
    a.shared,a.cap,a.table,?_,?_,?_,?_⟩
  · exact fun j lt no => (step.same j (by omega) (a.away lt no)).trans (a.old j lt no)
  · intro j hit
    rcases Mini.State.owns_push.mp hit with old|append
    · exact a.fresh j old
    · have := new _ append
      omega
  · intro hit
    rcases Mini.State.touches_push.mp hit with old|append
    · exact a.outside old
    · have := new _ append
      unfold idx at this
      omega
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne (fun hit => free (Mini.State.owns_push.mpr (.inl hit))))
  · exact step.holes j ge hi (fun hit => free (Mini.State.owns_push.mpr (.inr hit)))

theorem last_success (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n x.loc) mid v 0)
    (f : Scan.Frame mid s q (temp m s q n x.loc).f.site v (idx (temp m s q n x.loc)) paid)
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
  obtain ⟨next,run,step,now,charge⟩ := Append.success (i := Syntax.extra.info)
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

def Filled (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : Mini.State)
    (n : Nat) (last : Option Item) (b : Budget) (k : Code) (vs : Stack) : Prop :=
  let g := temp m s q n (arg last)
  ∃ (mid : Memory) (v : Mini.State) (paid : Budget), Pending g mid v paid q.size ∧
    Copy.Passed (b.spend .allocation) v.size paid ∧ v.size = count q last ∧
    v.contents = desired q last ∧ To p start (.live (commitCode k) vs mid)

variable {m : Memory} {s : Site} {q : Mini.State} {p : Program} {k : Code} {vs stack : Stack}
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
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.allocation alloc)
        ordinary safe room path)
    by_cases copies : paid.copies = 0
    · exact .inr (last_failed (x := x) link h a f guarded input steps (.copy alloc copies)
        ordinary safe room path)
    obtain ⟨out,run,done⟩ := last_success (x := x) (vs := vs) link h a f guarded input
      alloc copies eq space ordinary room
    refine .inl ⟨out,v.push (Append.nextItem mid x),_,done,?_,?_,?_,path.trans run⟩
    · rw [Mini.State.push_size]
      exact Scan.paid_snoc steps alloc copies
    · rw [Mini.State.push_size,eq]; rfl
    · rw [desired,← contents]
      simp [Mini.State.push,Mini.State.contents,values,Append.nextItem]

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

end Theseus.Applications.Rebuild
