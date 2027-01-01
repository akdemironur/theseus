import M08Temporary

/-! The copy frontier records exactly which new blocks may still be
live. An optional append extends it on success and only adds holes
on refusal. The only source parameter is the cursor identifier. -/
namespace Theseus.Library.Mini.Prefix
open Logic Logic.Indexed

def indexed (cursor : String) (g : Growth) (j : Nat) : Scope :=
  {g.f.scheduled with
    names := (cursor,⟨j,0⟩) :: g.f.scheduled.names,
    owned := j :: g.f.scheduled.owned}

def prepared (cursor : String) (g : Growth) (b : Budget) : Memory :=
  ⟨(g.result b).blocks.push (some (index cursor 0)),indexed cursor g (g.f.bs.size+9) :: g.f.rest⟩

abbrev idx (g : Growth) := g.f.bs.size+9

structure Frontier (cursor : String) (g : Growth) (m : Memory) (v : State) (d : Nat) : Prop where
  scopes : m.scopes = indexed cursor g (idx g) :: g.f.rest
  size : m.blocks.size = g.f.bs.size+10+7*v.size+d
  shared : v.plan = g.r
  cap : v.cap = g.cap
  table : v.table = g.table
  located : Located (g.f.bs.size + 10) v
  old : ∀ j, j < g.f.bs.size → ¬g.r.owns j → m.blocks[j]? = g.f.bs[j]?
  fresh : ∀ j, v.owns g.f.site j → g.f.bs.size ≤ j
  outside : ¬v.touches g.f.site (idx g)
  holes : ∀ j, g.f.bs.size ≤ j → j < m.blocks.size → j ≠ idx g →
    ¬v.owns g.f.site j → m.blocks[j]? = some none

variable {cursor : String} {m mid out : Memory} {s : Site} {q v : State} {j : Nat} {g : Growth} {a d : Nat}
  {b c : Budget} {n : Nat} {last : Addr}

theorem bounds (hit : g.state.owns g.f.site j) :
    g.f.bs.size ≤ j ∧ j ≤ g.table := by
  rcases hit with site|⟨_,rfl⟩|⟨_,mem,_⟩
  · have hi : j ≤ g.f.bs.size+4 := site.2
    exact ⟨site.1,by unfold Growth.table; omega⟩
  · exact ⟨by simp [Growth.state,Growth.table],Nat.le_refl _⟩
  · cases mem

theorem prepare_size (h : PlanAt g.f.before g.r b) :
    (prepared cursor g b).blocks.size = g.f.bs.size+10 := by
  simp [prepared,Growth.result_size h]

theorem prepare_prior (lt : j < (g.result b).blocks.size) :
    (prepared cursor g b).blocks[j]? = (g.result b).blocks[j]? := by
  simp [prepared,Array.getElem?_push,Nat.ne_of_lt lt]

theorem prepare_earlier (h : PlanAt g.f.before g.r b)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
    (prepared cursor g b).blocks[j]? = g.f.bs[j]? :=
  (prepare_prior (by rw [Growth.result_size h]; omega)).trans ((Growth.created h).other j lt no)

theorem prepare_runtime (h : PlanAt g.f.before g.r b) :
    (prepared cursor g b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,prepared,indexed,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem prepare_slot (h : PlanAt g.f.before g.r b) :
    Slot (prepared cursor g b) ⟨g.f.bs.size+9,0⟩ (index cursor 0) 0 .int .live (.num 0) := by
  refine ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,prepare_runtime (cursor := cursor) h⟩
  simp only [prepared,Array.getElem?_push,Growth.result_size h,ite_true]

theorem prepare_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (prepared cursor g b) g.r (b.spend .allocation) :=
  (Growth.result_plan h).transport (fun _ _ lt => prepare_prior (cursor := cursor) lt) (prepare_runtime (cursor := cursor) h)

theorem prepare_tmp (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (le : g.cap ≤ limit) :
    Ready (prepared cursor g b) g.f.site g.state :=
  (Growth.result_ready h pos le).extend (fun _ lt => prepare_prior (cursor := cursor) lt) (prepare_runtime (cursor := cursor) h)

theorem prepare_old (h : Ready g.f.before s q) (plan : PlanAt g.f.before g.r b)
    (eq : g.r = q.plan) : Ready (prepared cursor g b) s q := by
  have pl : PlanLayout (prepared cursor g b) q.plan := eq ▸ (prepare_plan (cursor := cursor) plan).layout
  exact h.replan pl (fun j hit lt =>
    prepare_earlier (cursor := cursor) plan lt (fun own => h.layout.external j hit (eq ▸ own)))

theorem prepare_retired (h : PlanAt g.f.before g.r b)
    (lo : g.f.bs.size+5 ≤ j) (hi : j < g.table) : (prepared cursor g b).blocks[j]? = some none := by
  have lt : j < (g.result b).blocks.size := by
    rw [Growth.result_size h]
    unfold Growth.table at hi
    omega
  exact (prepare_prior (cursor := cursor) lt).trans ((Growth.created h).retired j lo hi)

theorem Frontier.of_progress {tmp : String} (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap)
    (step : Progress ⟨tmp,cursor⟩ (prepared cursor g b) m s q g.f.site g.state v (idx g) c a d)
    (shared : q.plan = g.r) : Frontier cursor g m v d := by
  have sz := prepare_size (cursor := cursor) h
  have old (j : Nat) (lt : j < g.f.bs.size) (no : ¬g.r.owns j) :
      ¬writes g.f.site g.state (idx g) j := by
    rintro ((temp|plan)|eq)
    · exact Nat.not_le_of_lt lt (bounds temp).1
    · exact no plan
    · unfold idx at eq; omega
  have count : v.size = a := by simpa [Growth.state,State.size] using step.size
  have cap : v.cap = g.cap := step.cap
  have table : v.table = g.table := step.table
  refine ⟨step.effect.scopes,by rw [step.effect.size,sz,count]; omega,step.frame.shared.trans shared,
    cap,table,?_,?_,?_,step.frame.outside.2,?_⟩
  · apply step.located
    · exact sz
    · intro i x hit
      have impossible : i < 0 := hit.within
      omega
  · exact fun j lt no => (step.effect.same j (by omega) (old j lt no)).trans
      (prepare_earlier (cursor := cursor) h lt no)
  · rintro j (site|⟨_,eq⟩|item)
    · exact site.1
    · rw [← eq,table]; simp [Growth.table]
    rcases step.fresh j item with ⟨_,mem,_⟩|high
    · cases mem
    · omega
  · intro j lo hi ne no
    rcases Nat.lt_or_ge j (prepared cursor g b).blocks.size with lt|ge
    · have site : ¬g.f.site.owns j := fun own => no (.inl own)
      have above : g.f.bs.size+5 ≤ j :=
        Nat.lt_of_not_ge (fun le => site ⟨lo,le⟩)
      have diff : g.table ≠ j :=
        fun eq => no (.inr (.inl ⟨by rw [cap]; omega,table.trans eq⟩))
      unfold Growth.table at diff
      unfold idx at ne
      exact step.effect.dead j (prepare_retired (cursor := cursor) h above (by unfold Growth.table; omega))
    exact step.effect.holes j ge hi (fun hit => no (.inr (.inr hit)))

theorem Frontier.apart (a : Frontier cursor g m v d) (h : Ready g.f.before s q) :
    ∀ j, q.owns s j → ¬v.owns g.f.site j :=
  fun _ hit own => Nat.not_le_of_lt (h.present (.inl hit)) (a.fresh _ own)

theorem Frontier.away (a : Frontier cursor g m v d)
    (lt : j < g.f.bs.size) (no : ¬g.r.owns j) : ¬v.touches g.f.site j := by
  rintro (hit|pl)
  · exact Nat.not_le_of_lt lt (a.fresh _ hit)
  · exact no (a.shared ▸ pl)

theorem Frontier.lower (a : Frontier cursor g mid v d) : g.f.bs.size+10 ≤ mid.blocks.size := by
  rw [a.size]; omega

variable {x : Item}

theorem Frontier.refused (a : Frontier cursor g mid v 0) (step : Changes mid out d v.plan.owns) :
    Frontier cursor g out v d := by
  have sz := a.size
  have low := a.lower
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,sz,Nat.add_zero],a.shared,a.cap,a.table,a.located,
    ?_,a.fresh,a.outside,?_⟩
  · exact fun j lt no => (step.same j (by omega) (fun hit => no (a.shared ▸ hit))).trans
      (a.old j lt no)
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne free)
  · exact step.retired j ge hi

theorem Frontier.pushed (a : Frontier cursor g mid v 0)
    (step : Added mid out 7 (v.touches g.f.site) (Append.nextItem mid x).owns) :
    Frontier cursor g out (v.push (Append.nextItem mid x)) 0 := by
  have low := a.lower
  have new (j : Nat) (hit : (Append.nextItem mid x).owns j) : mid.blocks.size ≤ j := by
    simp only [Append.nextItem,Item.owns] at hit
    omega
  refine ⟨step.scopes.trans a.scopes,by rw [step.size,a.size,State.push_size]; omega,
    a.shared,a.cap,a.table,a.located.push a.size,?_,?_,?_,?_⟩
  · exact fun j lt no => (step.same j (by omega) (a.away lt no)).trans (a.old j lt no)
  · intro j hit
    rcases State.owns_push.mp hit with old|append
    · exact a.fresh j old
    · have := new _ append
      omega
  · intro hit
    rcases State.touches_push.mp hit with old|append
    · exact a.outside old
    · have := new _ append
      unfold idx at this
      omega
  intro j lo hi ne free
  rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
  · exact step.dead j (a.holes j lo lt ne (fun hit => free (State.owns_push.mpr (.inl hit))))
  · exact step.holes j ge hi (fun hit => free (State.owns_push.mpr (.inr hit)))

end Theseus.Library.Mini.Prefix

namespace Theseus.Library.Mini.Source

def growTemp := Stmt.seq [.decl ⟨"d10",ty,false⟩
  (.construct (info "66:16" ty) tableCtorName
    [deref "66:20" planTy (load "66:21" plan),readVar "66:27" "d8"])]
def growIndex := Stmt.seq [.decl ⟨"d11",.int,false⟩ (.lit (info "67:13") 0)]
def copyGuard := Expr.binary (info "68:12" .bool) "<" (readVar "68:12" "d11") (load "68:16" count)
def tempAddress (pos : String) := addr pos ty (variableAt pos "d10" ty)
def copyArg := Expr.cast (info "69:18" trackedTy .lvalue) "NoOp"
  (element "69:18" "69:19" (readVar "69:24" "d11"))
def copyOne := Expr.call (info "69:7" .void) appendName [tempAddress "69:7",copyArg]
def copyInc := Stmt.eval (.binary (info "70:7" .int .lvalue) "+="
  (variableAt "70:7" "d11" .int) (.lit (info "70:12") 1))
def copyStep := Stmt.block [.eval copyOne,copyInc]
def copyLoop := Stmt.loop copyGuard copyStep .skip true
def lastTest := Expr.binary (info "72:9" .bool) "!=" (readVar "72:9" "d9" ptrTy) (null "72:17" ptrTy)
def lastCall := Expr.call (info "72:26" .void) appendName [tempAddress "72:26",
  deref "72:37" trackedTy (readVar "72:38" "d9" ptrTy)]
def growLast := Stmt.branch lastTest (.block [.eval lastCall]) .skip
def growSelf := Stmt.seq [.decl ⟨"d12",ty,true⟩ (deref "73:24" ty (readVar "73:25" "this" (.ptr ty)))]
def growAssign := Stmt.eval (.call (info "74:5" ty .lvalue) assignName
  [addr "74:10" ty (variableAt "74:5" "d12" ty),
    .cast (info "74:12" ty .xvalue) "NoOp" (variableAt "74:38" "d10" ty)])
def growBody := [growTemp,growIndex,copyLoop,growLast,growSelf,growAssign]
def grow : Func := ⟨growName,[receiver ty,⟨"d8",.int,false⟩,⟨"d9",ptrTy,false⟩],
  .void,.seq [.block growBody],false⟩

theorem grow_def {p : Program} (link : p = App.program) :
    p.funcs.find? (·.name == growName) = some grow := by subst p; rfl

end Theseus.Library.Mini.Source

/-! A receiver, capacity and tail pointer occupy three consecutive slots.
The binding names come from each caller's entry proof. Releasing this
frame on either exit must preserve all storage outside those slots. -/
namespace Theseus.Library.Mini.ParameterFrame
open Logic Logic.Indexed

def close (m out : Memory) : Memory :=
  ⟨((out.blocks.setIfInBounds (m.blocks.size+2) none).setIfInBounds (m.blocks.size+1) none).setIfInBounds
    m.blocks.size none,m.scopes⟩

structure Returning (names : List (String × Addr)) (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) : Prop where
  scopes : out.scopes = {names, owned := [m.blocks.size+2,m.blocks.size+1,m.blocks.size]} :: m.scopes
  receiver : out.blocks[m.blocks.size]? = some (some (Method.self cls s.loc))
  capacity : out.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n)))
  pointer : out.blocks[m.blocks.size+2]? = some (some (Method.param ptrTy (.ptr last)))

variable {names : List (String × Addr)} {m out : Memory} {s : Site} {n j : Nat} {last : Addr}
  {p : Program} {k : Code} {vs : Stack} {ex : ExceptionObject}

@[simp] theorem close_size : (close m out).blocks.size = out.blocks.size := by simp [close]

theorem close_other (free : j < m.blocks.size ∨ m.blocks.size+3 ≤ j) :
    (close m out).blocks[j]? = out.blocks[j]? := by
  simp (disch := omega) [close,Array.getElem?_setIfInBounds_ne]

theorem Returning.dead (h : Returning names m s n last out)
    (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) :
    (close m out).blocks[j]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp h.pointer).choose
  rcases show j = m.blocks.size ∨ j = m.blocks.size+1 ∨ j = m.blocks.size+2 by omega with eq|eq|eq
  all_goals
    subst j
    simp only [close,Array.getElem?_setIfInBounds,Array.size_setIfInBounds,ite_true]
    repeat' first | rfl | omega | split

theorem Returning.preserves (h : Returning names m s n last out) {r : Nat}
    (dead : out.blocks[r]? = some none) : (close m out).blocks[r]? = some none := by
  by_cases outside : r < m.blocks.size ∨ m.blocks.size+3 ≤ r
  · exact (close_other outside).trans dead
  · exact h.dead (by omega) (by omega)

theorem Returning.leave (h : Returning names m s n last out) :
    out.actions = [] ∧ out.leave = close m out := by
  refine ⟨by simp [Memory.actions,h.scopes,Memory.noExits],?_⟩
  let old : Memory := ⟨out.blocks,m.scopes⟩
  let mid : Memory := ⟨out.blocks.setIfInBounds (m.blocks.size+2) none,m.scopes⟩
  let done : Memory := ⟨mid.blocks.setIfInBounds (m.blocks.size+1) none,m.scopes⟩
  have second : mid.blocks[m.blocks.size+1]? = some (some (Method.param .int (.num n))) := by
    simp (disch := omega) [mid,h.capacity,Array.getElem?_setIfInBounds_ne]
  have first : done.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
    simp (disch := omega) [done,mid,h.receiver,Array.getElem?_setIfInBounds_ne]
  simp only [Memory.leave,h.scopes,List.foldl_cons,List.foldl_nil]
  change Method.release (Method.release (Method.release old (m.blocks.size+2)) (m.blocks.size+1))
    m.blocks.size = _
  rw [Method.release_param (m := old) h.pointer]
  change Method.release (Method.release mid (m.blocks.size+1)) m.blocks.size = _
  rw [Method.release_param (m := mid) second]
  exact Method.release_param (m := done) (t := .ptr ty) (v := .ptr s.loc) first

theorem Returning.normal (h : Returning names m s n last out) :
    To p (.live (.endCall growName .void :: k) vs out) (.live k (.unit :: vs) (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out) rfl rfl (To.leave empty)

theorem Returning.unwind (h : Returning names m s n last out) :
    To p (.live (.propagate ex :: .endCall growName .void :: k) vs out)
      (.live (.propagate ex :: k) vs (close m out)) := by
  obtain ⟨empty,back⟩ := h.leave
  rw [← back]
  exact Arguments.propagate rfl empty

variable {t : Site} {b : Budget} {r : Plan} {q : State} {phase : Phase}

theorem close_Ready (h : Ready out t q phase) (rt : m.constantFloor = none)
    (free : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 → ¬q.touches t j) :
    Ready (close m out) t q phase := by
  refine h.transport (fun j owned _ => close_other ?_) rt
  by_cases lo : m.blocks.size ≤ j
  · exact .inr (Nat.le_of_not_lt (fun hi => free j lo hi owned))
  · exact .inl (Nat.lt_of_not_le lo)

theorem close_plan (h : PlanAt out r b) (rt : m.constantFloor = none)
    (free : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 → ¬r.owns j) :
    PlanAt (close m out) r b := by
  refine h.transport (fun j owned _ => close_other ?_) rt
  by_cases lo : m.blocks.size ≤ j
  · exact .inr (Nat.le_of_not_lt (fun hi => free j lo hi owned))
  · exact .inl (Nat.lt_of_not_le lo)

theorem refusal (h : Ready m s q) (budget : PlanAt m q.plan b)
    {mid : Memory} (ret : Returning names m s n last mid) (sz : mid.blocks.size = m.blocks.size+12)
    (error : mid.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)))
    (holes : ∀ j, m.blocks.size+3 ≤ j → j < m.blocks.size+11 → mid.blocks[j]? = some none)
    (keep : ∀ j, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?) :
    let out := close m mid
    out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+12 ∧
    out.blocks[m.blocks.size+11]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, m.blocks.size ≤ j → j < m.blocks.size+11 → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
    Ready out s q ∧ PlanAt out q.plan b := by
  intro out
  have old (j : Nat) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (close_other (.inl lt)).trans (keep j lt)
  refine ⟨rfl,close_size.trans sz,(close_other (.inr (by omega))).trans error,?_,old,
    h.extend old h.runtime,budget.transport (fun _ _ => old _) h.runtime⟩
  intro j lo hi
  rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
  · exact ret.dead lo lt
  · exact ret.preserves (holes _ ge hi)

end Theseus.Library.Mini.ParameterFrame

/-! Entry into copy_and_grow. The three value parameters have
independent automatic storage. The pointer can be null or name a
tracked element, including an element in the source vector. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

def scope (h : Nat) : Scope :=
  {names := [("d9",⟨h+2,0⟩),("d8",⟨h+1,0⟩),("this",⟨h,0⟩)], owned := [h+2,h+1,h]}

def frame (m : Memory) (s : Site) (n : Nat) (last : Addr) : Memory :=
  ⟨((m.blocks.push (some (Method.self cls s.loc))).push (some (Method.param .int (.num n)))).push
    (some (Method.param ptrTy (.ptr last))),scope m.blocks.size :: m.scopes⟩

variable {m out : Memory} {s t : Site} {n j : Nat} {last : Addr} {b : Budget} {r : Plan}
  {q : State} {p : Program} {k : Code} {vs stack : Stack} {order : List Nat} {i : Info}
  {phase : Phase}

@[simp] theorem size : (frame m s n last).blocks.size = m.blocks.size+3 := by simp [frame]

theorem prior (lt : j < m.blocks.size) : (frame m s n last).blocks[j]? = m.blocks[j]? := by
  slot_lookup [frame]

theorem runtime (h : m.constantFloor = none) : (frame m s n last).constantFloor = none := by
  simpa [Memory.constantFloor,frame,scope] using h

theorem ready (h : Ready m s q) : Ready (frame m s n last) s q :=
  h.extend (fun _ lt => prior lt) (runtime h.runtime)

theorem plan (h : PlanAt m r b) : PlanAt (frame m s n last) r b :=
  h.transport (fun _ _ lt => prior lt) (runtime h.layout.direct.runtime)

theorem self : (frame m s n last).blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
  simp only [frame,Array.getElem?_push,Array.size_push]; repeat' first | rfl | omega | split

theorem receiver (h : Ready m s q) : Context (frame m s n last) s q := by
  have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,self⟩

theorem capacity (rt : m.constantFloor = none) :
    Slot (frame m s n last) ⟨m.blocks.size+1,0⟩ (Method.param .int (.num n)) 0 .int .live (.num n) :=
  ⟨Nat.succ_ne_zero _,by simp only [frame,Array.getElem?_push,Array.size_push]; repeat' first | rfl | omega | split,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
    trivial,runtime rt⟩

theorem pointer (rt : m.constantFloor = none) :
    Slot (frame m s n last) ⟨m.blocks.size+2,0⟩ (Method.param ptrTy (.ptr last))
      0 ptrTy .live (.ptr last) :=
  ⟨Nat.succ_ne_zero _,by simp only [frame,Array.getElem?_push,Array.size_push]; rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,
    trivial,runtime rt⟩

theorem enterFunction_eq (link : p = App.program) (h : Ready m s q)
    (room : m.blocks.size+3 ≤ 2^31) :
    enterFunction p growName [.ptr s.loc,.num n,.ptr last] k vs m =
      .ok (.live (.exec Source.grow.body :: .endCall growName .void :: k) vs (frame m s n last)) := by
  let once := Method.frame cls s.loc .none m
  let twice := Method.frame cls s.loc (.val "d8" n) m
  have first : bindParam m.enter (Source.receiver ty) (.ptr s.loc) = .ok once := by
    have bound : ¬m.enter.blocks.size ≥ 2^31 := by change ¬m.blocks.size ≥ 2^31;omega
    simp [Source.receiver,bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have second : bindParam once ⟨"d8",.int,false⟩ (.num n) = .ok twice := by
    have size : once.blocks.size = m.blocks.size+1 := by simp [once,Method.frame,Method.Arg.attach]
    have bound : ¬once.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have third : bindParam twice ⟨"d9",ptrTy,false⟩ (.ptr last) = .ok (frame m s n last) := by
    have size : twice.blocks.size = m.blocks.size+2 := by simp [twice,Method.frame,Method.Arg.attach]
    have bound : ¬twice.blocks.size ≥ 2^31 := by omega
    simp [bindParam,Memory.bind,Memory.reserve,bound,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rw [size]
    rfl
  have rt : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
  have named := h.layout.vector.direct.recordName
  simp [enterFunction,Source.grow_def link,Source.grow,rt,named,List.foldlM,first,second,third,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem enter (link : p = App.program) (h : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.num n,.ptr last],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+3 ≤ 2^31) :
    To p (.live (.invoke i growName order :: k) stack m)
      (.live (Source.growBody.map Instr.exec ++ .leave :: .endCall growName .void :: k)
        vs (frame m s n last).enter) := by
  refine To.step (u := .live (.exec Source.grow.body :: .endCall growName .void :: k)
    vs (frame m s n last)) ?_ rfl (Arguments.seq.trans Arguments.block)
  have method : isMethod p growName = true := by rw [isMethod,Source.grow_def link]; rfl
  have active := h.layout.vector.direct
  change [(dispatch p (.invoke i growName order) k stack m).2] = _
  simp [dispatch,show isVirtual growName = false by rfl,invoke,hd,method,enterFunction_eq link h room,
    checked,pop,active.mostDerived,ordinary _ _,active.checkCall (.inl rfl),Bind.bind,Except.bind]

/-! A body may allocate, transfer ownership and unwind before it leaves
the three arguments behind. Retiring those arguments preserves both
the earlier blocks and every block appended by the body. -/
export ParameterFrame (close close_other close_size close_Ready close_plan)

abbrev Returning (m : Memory) (s : Site) (n : Nat) (last : Addr) (out : Memory) :=
  ParameterFrame.Returning (scope m.blocks.size).names m s n last out

theorem returning (rt : m.constantFloor = none)
    (scopes : out.scopes = (frame m s n last).scopes)
    (keep : ∀ j, m.blocks.size ≤ j → j < m.blocks.size+3 →
      out.blocks[j]? = (frame m s n last).blocks[j]?) : Returning m s n last out :=
  ⟨scopes,(keep _ (by omega) (by omega)).trans self,
    (keep _ (by omega) (by omega)).trans (capacity rt).present,
    (keep _ (by omega) (by omega)).trans (pointer rt).present⟩

theorem frame_dead (dead : m.blocks[j]? = some none) :
    (frame m s n last).blocks[j]? = some none :=
  (prior (Array.getElem?_eq_some_iff.mp dead).choose).trans dead

theorem close_kept (lt : j < m.blocks.size)
    (keep : out.blocks[j]? = (frame m s n last).blocks[j]?) :
    (close m out).blocks[j]? = m.blocks[j]? :=
  (close_other (.inl lt)).trans (keep.trans (prior lt))

theorem close_dead (h : Returning m s n last out) (dead : out.blocks[j]? = some none) :
    (close m out).blocks[j]? = some none := h.preserves dead

theorem immediate (h : m.constantFloor = none) :
    Returning m s n last (frame m s n last) :=
  returning h rfl (fun _ _ _ => rfl)

end Theseus.Library.Mini.Grow

/-! Ending any number of live direct scalar members. Member order is
declaration order, independent of block numbers and byte offsets.
The resulting ended subobjects are still attached to their parent. -/
namespace Theseus.Library.ScalarFields
open Logic OneField

structure Field where
  id : String
  block : Nat
  offset : Nat

def Field.loc (f : Field) : Addr := ⟨f.block,0⟩
def Field.desc (f : Field) : Member := ⟨f.id,false,some f.loc,f.offset⟩
def Field.action (f : Field) : String × Value := ("",.loc f.loc)
def Field.destroy (f : Field) := Instr.destroy "" (.loc f.loc)
def Field.Live (f : Field) (m : Memory) (root : Nat) :=
  f.block ≠ 0 ∧ ∃ t v, Memory.scalarElement t = true ∧
    m.blocks[f.block]? = some (some (member root f.offset t v))
def Field.Ended (f : Field) (bs : Array (Option Block)) (root : Nat) :=
  ∃ t v, bs[f.block]? = some (some (ended (member root f.offset t v)))
def locations (xs : List Field) := xs.map Field.block

structure Shape (b : Block) (xs : List Field) : Prop where
  complete : b.storage ≠ .member
  whole : b.whole = none
  elems : b.elements = none
  pending : b.pending = none
  fields : b.fields = xs.map Field.desc

structure Ended (m out : Memory) (root : Nat) (xs : List Field) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  same : ∀ j, j ∉ locations xs → out.blocks[j]? = m.blocks[j]?
  members : ∀ f ∈ xs, f.Ended out.blocks root

variable {m : Memory} {root j : Nat} {b : Block} {p : Program} {k : Code} {vs : Stack}
  {xs : List Field} {f : Field}

theorem Field.Live.mk {t : Ty} {v : Value} (nz : f.block ≠ 0)
    (present : m.blocks[f.block]? = some (some (member root f.offset t v)))
    (scalar : Memory.scalarElement t = true) : f.Live m root := ⟨nz,t,v,scalar,present⟩

theorem locations.cons : locations (f :: xs) = f.block :: locations xs := rfl

theorem actions (live : ∀ f ∈ xs, f.Live m root) :
    m.fieldActions (xs.map Field.desc) = xs.reverse.map Field.action := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨_,_,_,_,present⟩ := live f (.head _)
    have tail := ih (fun g h => live g (.tail f h))
    unfold Memory.fieldActions at tail ⊢
    rw [List.map_cons,List.reverse_cons,List.filterMap_append,tail,
      List.reverse_cons,List.map_append]
    simp [Field.desc,Field.loc,Field.action,List.filterMap_cons,guard,present,member]
    rfl

theorem run (live : ∀ f ∈ xs, f.Live m root) (unique : (locations xs).Nodup) :
    ∃ out, To p (.live (xs.map Field.destroy ++ k) vs m) (.live k vs out) ∧
      Ended m out root xs := by
  induction xs generalizing m with
  | nil => exact ⟨m,Segment.refl,rfl,rfl,fun _ _ => rfl,by simp⟩
  | cons f xs ih =>
    obtain ⟨nz,t,v,scalar,present⟩ := live f (.head _)
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have ne (g : Field) (hg : g ∈ xs) : f.block ≠ g.block :=
      fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
    let mid := replace m f.block (ended (member root f.offset t v))
    have active : ∀ g ∈ xs, g.Live mid root := by
      intro g hg
      obtain ⟨n,u,w,scalar,slot⟩ := live g (.tail f hg)
      exact ⟨n,u,w,scalar,by simp [mid,replace,ne g hg,slot]⟩
    obtain ⟨out,path,done⟩ := ih active rest
    refine ⟨out,(destroy_member (a := f.loc) nz present scalar).trans path,done.scopes,
      done.size.trans (by simp [mid,replace]),?_,?_⟩
    · intro j outside
      obtain ⟨notFirst,other⟩ := not_or.mp (mt List.mem_cons.mpr outside)
      rw [done.same j other]
      simp [mid,replace,Ne.symm notFirst]
    · intro g hg
      rcases List.mem_cons.mp hg with rfl|inside
      · refine ⟨t,v,?_⟩
        rw [done.same _ fresh]
        simp [mid,replace,(Array.getElem?_eq_some_iff.mp present).choose]
      · exact done.members _ inside

theorem endMembers (shape : Shape b xs) (header : m.blocks[root]? = some (some b))
    (live : ∀ f ∈ xs, f.Live m root) (unique : (locations xs).Nodup) :
    ∃ out, To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m)
        (.live (.endObject (.loc ⟨root,0⟩) :: k) vs out) ∧ Ended m out root xs := by
  have rev : locations xs.reverse = (locations xs).reverse := by simp [locations]
  obtain ⟨out,path,done⟩ := run (p := p) (vs := vs) (k := .endObject (.loc ⟨root,0⟩) :: k)
    (xs := xs.reverse) (fun f h => live f (List.mem_reverse.mp h)) (by rw [rev]; exact List.pairwise_reverse.mpr (unique.imp Ne.symm))
  refine ⟨out,To.step ?_ rfl path,done.scopes,done.size,?_,?_⟩
  · change [State.live (memberCode (.loc ⟨root,0⟩) m ++ k) vs m] = _
    simp only [memberCode,Memory.memberActions,header,shape.elems,shape.fields,actions live,
      List.map_map,List.append_assoc,List.singleton_append]
    rfl
  · exact fun j h => done.same j (by simpa only [rev,List.mem_reverse] using h)
  · exact fun f h => done.members f (List.mem_reverse.mpr h)

end Theseus.Library.ScalarFields

/-! After the scalar subobjects end, the machine retires the complete
object and exactly those member blocks. This uses the real recursive
retirement fuel and works for nonconsecutive member addresses. -/
namespace Theseus.Library.ScalarFields
open Logic OneField

abbrev Blocks := Array (Option Block)

def erase (bs : Blocks) (ids : List Nat) : Blocks :=
  ids.foldl (fun bs id => bs.setIfInBounds id none) bs

def visit (fuel : Nat) (bs : Blocks) (f : Member) :=
  match f.binding with
  | some a => if f.isRef then bs else Memory.retire fuel bs a.block
  | none => bs

variable {m mid : Memory} {root j : Nat} {b : Block} {p : Program} {k : Code} {vs : Stack}
  {xs : List Field} {f : Field} {bs : Blocks} {ids : List Nat}

theorem erase.cons : erase bs (j :: ids) = erase (bs.setIfInBounds j none) ids := rfl

@[simp] theorem erase.size : (erase bs ids).size = bs.size := by
  induction ids generalizing bs with
  | nil => rfl
  | cons j ids ih => rw [erase.cons,ih,Array.size_setIfInBounds]

theorem erase.other (outside : j ∉ ids) : (erase bs ids)[j]? = bs[j]? := by
  induction ids generalizing bs with
  | nil => rfl
  | cons i ids ih =>
    obtain ⟨ne,tail⟩ := not_or.mp (mt List.mem_cons.mpr outside)
    rw [erase.cons,ih tail,Array.getElem?_setIfInBounds_ne (Ne.symm ne)]

theorem erase.dead (inside : j ∈ ids) (lt : j < bs.size) : (erase bs ids)[j]? = some none := by
  induction ids generalizing bs with
  | nil => cases inside
  | cons i ids ih =>
    rw [erase.cons]
    by_cases tail : j ∈ ids
    · exact ih tail (by simpa using lt)
    · rw [erase.other tail,(List.mem_cons.mp inside).resolve_right tail]
      subst_vars
      simp_all

theorem fields (fuel : Nat) (unique : (locations xs).Nodup)
    (done : ∀ f ∈ xs, f.Ended bs root) :
    (xs.map Field.desc).foldl (visit (fuel+1)) bs = erase bs (locations xs) := by
  induction xs generalizing bs with
  | nil => rfl
  | cons f xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    obtain ⟨t,v,h⟩ := done f (.head _)
    have one : visit (fuel+1) bs f.desc = bs.setIfInBounds f.block none := by
      change Memory.retire (fuel+1) bs f.block = _
      rw [Memory.retire,h]
      rfl
    rw [List.map_cons,List.foldl_cons,one,locations.cons,erase.cons]
    apply ih rest
    intro g hg
    have ne : f.block ≠ g.block := fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
    obtain ⟨u,w,hit⟩ := done g (.tail _ hg)
    exact ⟨u,w,by simp [ne,hit]⟩

theorem finish (shape : Shape b xs) (hdr : mid.blocks[root]? = some (some b))
    (nz : root ≠ 0) (unique : (root :: locations xs).Nodup)
    (done : ∀ f ∈ xs, f.Ended mid.blocks root) :
    mid.finishDestruction (.loc ⟨root,0⟩) =
      ⟨erase mid.blocks (root :: locations xs),mid.scopes⟩ := by
  simp only [Memory.finishDestruction,hdr,ite_eq_right shape.complete]
  change Memory.mk (Memory.retire mid.blocks.size mid.blocks root) mid.scopes = _
  have bound := (Array.getElem?_eq_some_iff.mp hdr).choose
  obtain ⟨fuel,size⟩ : ∃ fuel, mid.blocks.size = fuel+1+1 := ⟨mid.blocks.size-2,by omega⟩
  rw [size,Memory.retire,hdr]
  simp only [shape.whole,shape.elems,shape.pending,shape.fields]
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
  refine congrArg (fun a => Memory.mk a mid.scopes) (fields (root := root) (bs :=
    mid.blocks.setIfInBounds root none) fuel rest ?_)
  intro g hg
  have ne : root ≠ g.block := fun eq => fresh (List.mem_map.mpr ⟨g,hg,eq.symm⟩)
  obtain ⟨u,w,hit⟩ := done g hg
  exact ⟨u,w,by simp [ne,hit]⟩

theorem teardown (shape : Shape b xs) (header : m.blocks[root]? = some (some b))
    (nz : root ≠ 0) (unique : (root :: locations xs).Nodup)
    (live : ∀ f ∈ xs, f.Live m root) (runtime : m.constantFloor = none) :
    ∃ out, To p (.live (.destroyMembers (.loc ⟨root,0⟩) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 (· ∈ root :: locations xs) (· ∈ root :: locations xs) := by
  obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
  obtain ⟨mid,path,done⟩ := endMembers (p := p) (k := k) (vs := vs) shape header live rest
  have hdr := (done.same _ fresh).trans header
  let out : Memory := ⟨erase mid.blocks (root :: locations xs),mid.scopes⟩
  have size : out.blocks.size = m.blocks.size := erase.size.trans done.size
  have same (j : Nat) (outside : j ∉ root :: locations xs) : out.blocks[j]? = m.blocks[j]? :=
    (erase.other outside).trans (done.same _ (fun t => outside (.tail _ t)))
  have occupied (j : Nat) (inside : j ∈ root :: locations xs) :
      ∃ block, m.blocks[j]? = some (some block) := by
    rcases List.mem_cons.mp inside with rfl|tail
    · exact ⟨_,header⟩
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp tail
    obtain ⟨_,_,_,_,hit⟩ := live f hf
    exact ⟨_,hit⟩
  refine ⟨out,path.trans (Segment.one ?_ rfl),done.scopes,?_,size,by omega,?_,?_,fun j _ => same j⟩
  · change [State.live k vs (mid.finishDestruction (.loc ⟨root,0⟩))] = _
    rw [finish shape hdr nz unique done.members]
  · simp only [Memory.constantFloor,out,done.scopes]
    exact runtime
  · intro j dead
    refine (same _ ?_).trans dead
    intro inside
    obtain ⟨_,hit⟩ := occupied j inside
    cases hit.symm.trans dead
  · intro j inside
    obtain ⟨_,hit⟩ := occupied j inside
    exact erase.dead inside (by rw [done.size]; exact (Array.getElem?_eq_some_iff.mp hit).choose)

end Theseus.Library.ScalarFields

namespace Theseus.Library.Method.Direct
open Logic

variable {m : Memory} {b : Block} {a : Addr} {cls : String} {W : Nat → Prop}
  {p : Program} {k : Code} {vs : Stack}

theorem during_change (h : Direct m a b cls) (own : W a.block) :
    Reclaim m (during m a b) 0 W (fun _ => False) := by
  have keep (j : Nat) (ne : a.block ≠ j) : (during m a b).blocks[j]? = m.blocks[j]? := by
    simp [during,OneField.replace,ne]
  have size : (during m a b).blocks.size = m.blocks.size := by simp [during,OneField.replace]
  refine ⟨rfl,h.runtime,size,by omega,?_,fun _ f => f.elim,?_⟩
  · intro j dead
    refine (keep _ ?_).trans dead
    rintro rfl
    cases h.present.symm.trans dead
  · intro j _ outside
    exact keep _ (fun eq => outside (eq ▸ own))

theorem begin_implicit (h : Direct m a b cls) (zero : a.index = 0)
    (live : b.phase = .live) (owed : b.owedAt = none) :
    To p (.live (.destroy "" (.loc a) :: k) vs m)
      (.live (.destroyMembers (.loc a) :: k) vs (during m a b)) := by
  have ok : m.implicitDestruction (.loc a) = .ok (during m a b) := by
    have storage : m.storageAt a = .ok b := by simp [Memory.storageAt,h.nz,h.present]
    have beginLife : m.beginDestruction (.loc a) = .ok (during m a b) := by
      simp only [Memory.beginDestruction,storage,Bind.bind,Except.bind,zero,live]
      rfl
    simp only [Memory.implicitDestruction,beginLife,storage,Bind.bind,Except.bind,h.ty,h.elems,live]
    rfl
  have valid : missingReplacement m (.loc a) = none := by
    simp [missingReplacement,h.present,owed]
  refine Segment.one ?_ ?_
  · change [autoDestroy p "" (.loc a) k vs m] = _
    simp [autoDestroy,destroyObject,ok,valid]
  · simp [RollbackTrace.observe,h.present,h.destroying.present]

end Theseus.Library.Method.Direct

/-! Applications of the shared member teardown to the four MiniVector
fields after its user destructor and to GrowthPlan's implicit destructor. -/
namespace Theseus.Library.Mini
open Logic ScalarFields

def Site.fields (s : Site) : List ScalarFields.Field :=
  [⟨"field:MiniVector/plan",s.root+1,0⟩,⟨"field:MiniVector/data",s.root+2,8⟩,⟨"field:MiniVector/n",s.root+3,16⟩,⟨"field:MiniVector/cap",s.root+4,20⟩]
def Plan.fields (r : Plan) : List ScalarFields.Field :=
  [⟨"field:GrowthPlan/allocations",r.root+1,0⟩,⟨"field:GrowthPlan/copies",r.root+2,4⟩,⟨"field:GrowthPlan/destroyed",r.root+3,8⟩]

variable {s : Site} {r : Plan} {m : Memory} {p : Program} {k : Code} {vs : Stack}
  {phase : Phase}

theorem Site.in_fields : (· ∈ s.root :: locations s.fields) = s.owns := by
  funext j
  simp [Site.owns,locations,Site.fields]
  omega

theorem Plan.in_fields : (· ∈ r.root :: locations r.fields) = r.owns := by
  funext j
  simp [Plan.owns,locations,Plan.fields]
  omega

theorem VectorLayout.teardown (h : VectorLayout m s phase) :
    ∃ out, To p (.live (.destroyMembers (.loc s.loc) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 s.owns s.owns := by
  have shape : Shape (s.header phase) s.fields := ⟨by simp [Site.header],rfl,rfl,rfl,rfl⟩
  have unique : (s.root :: locations s.fields).Nodup := by simp [locations,Site.fields]
  have live : ∀ f ∈ s.fields, f.Live m s.root := by
    obtain ⟨_,plan⟩ := h.plan
    obtain ⟨_,data⟩ := h.data
    obtain ⟨_,count⟩ := h.count
    obtain ⟨_,capacity⟩ := h.capacity
    intro f mem
    simp only [Site.fields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact .mk (by simp) plan rfl
    · exact .mk (by simp) data rfl
    · exact .mk (by simp) count rfl
    · exact .mk (by simp) capacity rfl
  rw [← Site.in_fields]
  exact ScalarFields.teardown shape h.direct.present h.direct.nz unique live h.direct.runtime

theorem PlanLayout.destroy (h : PlanLayout m r) :
    ∃ out, To p (.live (.destroy "" (.loc r.loc) :: k) vs m) (.live k vs out) ∧
      Reclaim m out 0 r.owns r.owns := by
  let mid := Method.Direct.during m r.loc (r.header .live)
  have shape : Shape (r.header .destroying) r.fields :=
    ⟨by simp [Plan.header],rfl,rfl,rfl,rfl⟩
  have unique : (r.root :: locations r.fields).Nodup := by simp [locations,Plan.fields]
  have live : ∀ f ∈ r.fields, f.Live mid r.root := by
    obtain ⟨a,left⟩ := h.allocations
    obtain ⟨b,copies⟩ := h.copies
    obtain ⟨c,count⟩ := h.destroyed
    intro f mem
    simp only [Plan.fields,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .mk (t := .int) (v := a) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.allocations] using left) rfl
    · exact .mk (t := .int) (v := b) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.copies] using copies) rfl
    · exact .mk (t := .int) (v := c) (by simp)
        (by simpa [mid,Method.Direct.during,OneField.replace,Plan.loc,Plan.destroyed] using count) rfl
  obtain ⟨out,run,change⟩ := ScalarFields.teardown (root := r.root) (p := p) (k := k) (vs := vs) shape
    h.direct.destroying.present h.direct.nz unique live h.direct.runtime
  rw [Plan.in_fields] at change
  have start := h.direct.during_change (W := r.owns) (by simp [Plan.owns,Plan.loc])
  exact ⟨out,(h.direct.begin_implicit rfl rfl rfl).trans run,
    (start.trans change).mono (fun _ a => a) (fun _ a => .inr a)⟩

end Theseus.Library.Mini

/-! Allocation refusal occurs with all scalar members live. Unwinding
executes member cleanup, with no call to the incomplete object's user
destructor. All eight provisional blocks become holes. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback

variable {g : Growth} {m : Memory} {b : Budget} {k rest : Code} {vs : Stack} {p : Program}
  {i : Info} {j : Nat} {ref bound : Expr}

theorem abort_prior (lt : j < g.f.bs.size+7) :
    g.aborted.blocks[j]? = g.inside.blocks[j]? := by
  slot_lookup [aborted,install,Method.padded,Object.holes,inside_size]

theorem returning (g : Growth) : g.Returning g.aborted := by
  refine ⟨rfl,?_,?_⟩
  · rw [abort_prior (by simp [self])]; exact g.receiver 4
  · rw [abort_prior (by simp [arg])]; exact g.capacity 4

theorem failed_before (lt : j < g.table) :
    g.failed.blocks[j]? = (Method.padded g.f.before 8).blocks[j]? := by
  have sz : (Method.padded g.f.before 8).blocks.size = g.table := Method.padded_size
  simp only [failed,install,Array.getElem?_push,sz,ite_eq_right (Nat.ne_of_lt lt)]

theorem failed_prior (lt : j < g.f.bs.size) : g.failed.blocks[j]? = g.f.bs[j]? := by
  rw [failed_before (by unfold table; omega)]
  exact Object.holes_at lt 8

theorem failed_hole (lo : g.f.bs.size ≤ j) (hi : j < g.table) :
    g.failed.blocks[j]? = some none := by
  rw [failed_before hi]
  exact (Changes.holes g.f.before 8 (fun _ => False)).retired j lo
    (by change j < (Method.padded g.f.before 8).blocks.size; rw [Method.padded_size]; exact hi)

theorem failed_last (g : Growth) :
    g.failed.blocks[g.table]? = some (some (errorBlock 71)) := by
  have sz : (Method.padded g.f.before 8).blocks.size = g.table := Method.padded_size
  rw [← sz]
  exact installed _ _

theorem failed_spec (g : Growth) :
    g.exception.blocks.size = g.f.bs.size+9 ∧
    g.exception.blocks[g.f.bs.size+8]? = some (some (Dynamic.Rollback.errorBlock 71)) ∧
    (∀ j, g.f.bs.size ≤ j → j < g.f.bs.size+8 → g.exception.blocks[j]? = some none) ∧
    (∀ j, j < g.f.bs.size → g.exception.blocks[j]? = g.f.bs[j]?) := by
  have eq : g.exception.blocks = g.failed.blocks := rfl
  rw [eq]
  exact ⟨by simp [Growth.failed,Dynamic.install,Method.padded_size,Fresh.before],
    g.failed_last,fun _ => Growth.failed_hole,fun _ => Growth.failed_prior⟩

theorem rollback_high (lo : g.f.bs.size+5 ≤ j) (hi : j < g.f.bs.size+9) :
    (g.close g.aborted).blocks[j]? = g.failed.blocks[j]? := by
  by_cases last : j = g.f.bs.size+8
  · subst j
    rw [show g.f.bs.size+8 = g.table from rfl,close_last,failed_last]
    have sz : (Method.padded g.inside 1).blocks.size = g.table := by
      rw [Method.padded_size,inside_size]; rfl
    rw [← sz]
    exact installed _ _
  rw [failed_hole (by omega) (by unfold table; omega)]
  have bound : g.aborted.blocks.size = g.f.bs.size+9 := by
    simp only [aborted,install,Array.size_push,Method.padded_size,inside_size]
  have fin : j = g.f.bs.size+5 ∨ j = g.f.bs.size+6 ∨ j = g.f.bs.size+7 := by omega
  rcases fin with rfl|rfl|rfl
  · simp [close,self,arg,bound]
  · simp [close,self,arg,bound]
  · simp only [close,arg,self,Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+5 ≠ g.f.bs.size+7),
      Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+6 ≠ g.f.bs.size+7)]
    slot_lookup [aborted,install,Method.padded,Object.holes,inside_size]

theorem abandon (plan : PlanAt g.f.before g.r b) :
    To p (.live (.destroyMembers (.loc g.f.site.loc) :: k) vs (g.close g.aborted))
      (.live k vs g.retired) := by
  let mid := g.close g.aborted
  have ready : VectorAt mid g.f.site g.initial .constructing := by
    refine (active plan).transport ?_ plan.destroyed.runtime
    intro j owned _
    have lt : j ≤ g.f.bs.size+4 := owned.2
    exact (close_prior (by omega)).trans (abort_prior (by omega))
  obtain ⟨out,path,change⟩ := ready.layout.teardown (p := p) (k := k) (vs := vs)
  have sz : mid.blocks.size = g.f.bs.size + 9 := by
    simp [mid,aborted,install,Method.padded,Object.holes]
  have eq : out = g.retired := by
    suffices blocks : out.blocks = g.failed.blocks from
      (show out = ⟨out.blocks,out.scopes⟩ from rfl).trans (by rw [blocks,change.scopes]; rfl)
    apply Array.ext_getElem?
    intro j
    by_cases live : j < g.f.bs.size
    · rw [change.same j (by omega) (fun h => Nat.not_le_of_gt live h.1)]
      exact (close_prior (by omega)).trans ((abort_prior (by omega)).trans
        ((g.earlier 4 j live).trans (failed_prior live).symm))
    by_cases owned : j ≤ g.f.bs.size+4
    · rw [change.freed j ⟨Nat.le_of_not_gt live,owned⟩]
      exact (failed_hole (by omega) (by unfold table; omega)).symm
    by_cases hi : j < mid.blocks.size
    · rw [change.same j hi (fun h => owned h.2)]
      exact rollback_high (by omega) (by omega)
    · have high : g.failed.blocks.size = g.f.bs.size+9 := by
        simp [failed,install,Method.padded,Object.holes,Fresh.before]
      rw [Array.getElem?_eq_none (by rw [change.size]; omega),Array.getElem?_eq_none (by omega)]
  exact eq ▸ path

theorem failure (link : p = App.program) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (zero : b.allocations = 0)
    (safe : escapesCleanup g.ex k = false) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live (.propagate g.ex :: .initLocal i g.f.binding g.f.site.loc :: k) vs g.retired) :=
  (raise link plan room type reference count ordinary zero safe).trans
    (g.returning.unwind.trans (abandon plan))

theorem failed_plan (plan : PlanAt g.f.before g.r b) :
    PlanAt g.retired g.r b :=
  plan.transport (fun _ _ lt => failed_prior lt) plan.destroyed.runtime

theorem failed_scope (empty : g.f.sc = {}) (next : nextUnwind g.ex k = .cleanup [.leave] rest) :
    To p (.live (.propagate g.ex :: .initLocal i g.f.binding g.f.site.loc :: k) vs g.retired)
      (.live (.propagate g.ex :: rest) vs g.exception) := by
  have clean : g.retired.actions = [] := by
    simp [retired,Memory.actions,Fresh.named,empty,Memory.noExits]
  have leave : g.retired.leave = g.exception := by
    simp only [Memory.leave,retired,Fresh.named,empty]
    change Method.release g.exception g.f.bs.size = _
    have hole : g.exception.blocks[g.f.bs.size]? = some none :=
      failed_hole (g := g) (Nat.le_refl _) (by simp [table])
    have sz : g.exception.blocks.size = g.f.bs.size+9 := by
      simp [exception,install,Method.padded,Object.holes]
    simp only [Method.release,hole,Memory.expire,sz]
    rw [Memory.retire,hole]
  rw [← leave]
  exact Arguments.propagate (by exact next) clean

end Theseus.Library.Mini.Growth
