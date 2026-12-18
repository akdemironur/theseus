import Theseus.LifetimeSafety

/-! Inversion at real machine instructions. None of the results below
requires a nonempty trace observation as a hypothesis. -/
namespace Theseus.Lifetime
open RollbackTrace

variable {p : Program} {mode : Policy} {s t : State} {m : Memory} {k : Code}
  {vs : Stack} {obj : Value} {d : String} {w : List Event}
  {i : Info} {order : List Nat} {dest : Option Value} {f : Param}

theorem LifetimeInvariant.dispatch
    (h : LifetimeInvariant p w (.live (.destroy d obj :: k) vs m))
    (step : Step p mode (.live (.destroy d obj :: k) vs m) t) :
    ∃ members root seen x q k' vs' out,
      CleanupOrder members root seen (x :: q) w ∧ Pending m (x :: q) ∧
      d = x.dtor ∧ obj = .loc x.addr ∧
      observe (.live (.destroy d obj :: k) vs m) t = [.entered x.ticket] ∧
      (x.block.storage = .member → x.ticket.Eligible m) ∧
      t = .live k' vs' out ∧ Pending out q ∧
      out.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) := by
  cases h with
  | active safe hist =>
    cases safe with
    | silent _ _ _ quiet _ => contradiction
    | enter pending _ st obs post more =>
      cases fixed_deterministic st (Single.fixed rfl step)
      obtain ⟨_,_,_,rfl,here⟩ := post
      cases hist with
      | cleaning order => exact ⟨_,_,_,_,_,_,_,_,order,pending,rfl,rfl,obs,
          pending.eligible (.head _),rfl,more.pending,here⟩

theorem LifetimeInvariant.transfer
    (h : LifetimeInvariant p w (.live (.initField i dest f :: k) vs m))
    (step : Step p mode (.live (.initField i dest f :: k) vs m) t) :
    ∃ x q k' vs' out, History false q w ∧ Pending m q ∧ Transfer m x t ∧
      observe (.live (.initField i dest f :: k) vs m) t = [.adopted x.ticket] ∧
      t = .live k' vs' out ∧ Pending out (x :: q) ∧ x.ticket.Eligible out := by
  cases h with
  | active safe hist =>
    cases safe with
    | silent _ _ _ quiet _ => contradiction
    | adopt pending _ kind act st single obs more =>
      cases fixed_deterministic st (single.fixed step)
      have post := act
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := post
      exact ⟨_,_,_,_,_,hist,pending,act,obs,rfl,more.pending,more.pending.eligible (.head _) kind⟩

theorem LifetimeInvariant.construction
    (h : LifetimeInvariant p w (.live (.construct i d order :: k) vs m))
    (step : Step p mode (.live (.construct i d order :: k) vs m) t) :
    ∃ a b k' vs' out c,
      recordDestination m k = .ok (some a) ∧ m.blocks[a.block]? = some (some b) ∧
      b.phase = .reserved ∧ b.ty = some i.ty ∧ t = .live k' vs' out ∧
      out.blocks[a.block]? = some (some c) ∧ c.phase = .constructing ∧
      c.generation = b.generation ∧ c.storage = b.storage ∧
      c.position = b.position ∧ c.destructor = none := by
  cases h with
  | active safe _ =>
    cases safe with
    | silent _ st single quiet _ =>
      cases fixed_deterministic st (single.fixed step)
      exact quiet

theorem LifetimeInvariant.retirement
    (h : LifetimeInvariant p w (.live (.endObject obj :: k) vs m))
    (step : Step p mode (.live (.endObject obj :: k) vs m) t) :
    ∃ a b out, obj = .loc a ∧ m.blocks[a.block]? = some (some b) ∧ IsRecord b ∧
      (b.phase = .constructing ∨ b.phase = .destroying) ∧ t = .live k vs out ∧
      ((b.storage = .auto ∧ NoRecords out) ∨
       (b.storage = .member ∧ out.blocks[a.block]? =
          some (some {b with phase := .ended, scalarPrefix := none, destructor := none}))) := by
  have heap := h.heap
  cases h with
  | active safe _ =>
    cases safe with
    | silent _ _ _ quiet _ =>
      obtain ⟨a,b,rfl,here,phase,recB⟩ := quiet
      cases step with
      | endObject finish =>
        cases finish with
        | nested slot member =>
          rw [here] at slot
          cases slot
          exact ⟨_,_,_,rfl,here,recB,phase,rfl,.inr ⟨member,
            by simp [(Array.getElem?_eq_some_iff.mp here).choose]⟩⟩
        | release cond =>
          have auto := (heap.info _ _ here recB).owner.resolve_right
            (fun mem => cond _ _ rfl here mem.1)
          exact ⟨_,_,_,rfl,here,recB,phase,rfl,.inl ⟨auto.1,heap.release here recB auto.1⟩⟩

theorem LifetimeInvariant.termination (h : LifetimeInvariant p w s)
    (step : Step p mode s (.final abort)) :
    ∃ i k vs m, ∃ x : Debt, s = .live (.throwValue i .int :: .drop :: .endCall x.dtor .void ::
      .drop :: .destroyMembers (.loc x.addr) :: k) vs m ∧
      m.blocks[x.addr.block]? = some (some {x.block with phase := .destroying}) ∧
      (∃ n e, p.funcs.find? (·.name == x.dtor) = some (method x.dtor n (dbody e true))) ∧
      ∀ ex, EscapesCleanup ex k := by
  have impossible {phase q} (bad : Safe p phase q (.final abort)) : False := by
    cases bad with
    | silent _ edge _ _ _ => cases edge
  cases h with
  | escaped => cases step
  | active safe _ =>
    cases safe with
    | done => cases step
    | escape _ _ cur _ =>
      obtain ⟨x,k,rfl,here,esc⟩ := cur
      exact ⟨_,_,_,_,x,rfl,here,esc⟩
    | silent _ st single _ more | adopt _ _ _ _ st single _ more =>
      cases fixed_deterministic st (single.fixed step)
      exact (impossible more).elim
    | enter _ _ st _ _ more | publish _ _ _ _ st _ more =>
      cases fixed_deterministic st (Single.fixed rfl step)
      exact (impossible more).elim
    | fail _ _ _ st _ => cases fixed_deterministic st (Single.fixed rfl step)

private theorem enabled (p : Program) (mode : Policy) (k : Code) (vs : Stack) (m : Memory) :
    ∃ t, Step p mode (.live k vs m) t := by
  rcases progress p (.live k vs m) with ⟨_,fin⟩ | ⟨_,_,st⟩
  · cases fin
  · exact ⟨_,step_sound st⟩

/-- Each successful registration has a visible consequence. For a member
the next instruction adopts exactly this receiver. For the lexical root
the exit sequence leads to entry of its own destructor. -/
theorem LifetimeInvariant.registration (mode : Policy)
    (h : LifetimeInvariant p w (.live (.register d obj :: k) vs m)) :
    ∃ a b u, obj = .loc a ∧ m.blocks[a.block]? = some (some b) ∧ b.phase = .constructing ∧
      ((b.storage = .member ∧
        Walk p mode (.live (.register d obj :: k) vs m) [.adopted ⟨a,0,d⟩] u) ∨
       (b.storage = .auto ∧
        Walk p mode (.live (.register d obj :: k) vs m) [.entered ⟨a,0,d⟩] u)) := by
  have inv := h
  cases h with
  | active safe _ =>
    cases safe with
    | silent _ st _ quiet more =>
      obtain ⟨a,b,out,i,dest,f,rest,scope,ss,rfl,here,phase,kind,_,rfl,rfl,_,sc,mem⟩ := quiet
      cases more with
      | silent _ _ _ bad _ => contradiction
      | adopt _ _ _ act step _ obs tail =>
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sc',exits,rfl,_⟩ := act
        rw [sc] at sc'
        cases sc'
        rw [exits, List.mem_singleton] at mem
        cases mem
        have zero := (tail.pending.valid _ (.head _)).2.2.2.2.1
        have run := Walk.single (mode := mode) (step_sound (step_complete step).choose_spec)
        rw [obs, Debt.ticket, zero] at run
        exact ⟨_,_,_,rfl,here,phase,.inl ⟨kind,.cons (step_sound (step_complete st).choose_spec) run⟩⟩
    | @publish _ _ _ _ _ x _ _ auto before st path more =>
      obtain ⟨b,here,phase,shape⟩ := before
      obtain ⟨tail,vs',out,pre⟩ := path
      have run := (Walk.single (mode := mode) (step_sound (step_complete st).choose_spec)).trans
        (pre.walk mode)
      have ready := inv.walk run
      obtain ⟨u,step⟩ := enabled p mode (x.ticket.instr :: tail) vs' out
      obtain ⟨_,_,_,y,_,_,_,_,_,pending,eq,addr,obs,_⟩ := ready.dispatch step
      have zero := (pending.valid y (.head _)).2.2.2.2.1
      have result := run.trans (Walk.single step)
      rw [Ticket.instr, obs, Debt.ticket, zero, ← Value.loc.inj addr, ← eq] at result
      rw [shape] at auto
      exact ⟨_,_,_,rfl,here,phase,.inr ⟨auto,result⟩⟩

/-- From any cut in cleanup, including inside a body, no further adoption
is possible. The remaining entries are forced by the current queue. -/
theorem Safe.cleanup {q : Queue} {o : Outcome} (safe : Safe p true q s)
    (run : Walk p mode s w (.final o)) :
    (o = .normal 0 ∧ w = (tickets q).map Event.entered) ∨
    (o = abort ∧ w <+: (tickets q).map Event.entered) := by
  generalize eq : State.final o = u at run
  induction run generalizing q with
  | refl =>
    cases eq
    cases safe with
    | done => exact .inl ⟨rfl,rfl⟩
    | silent _ st _ _ _ => cases st
  | cons edge rest ih =>
    cases safe with
    | done => cases edge
    | silent _ st single quiet more =>
      cases fixed_deterministic st (single.fixed edge)
      rw [quiet.empty, List.nil_append]
      exact ih more eq
    | enter _ _ st obs _ more =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      rw [obs]
      rcases ih more eq with ⟨rfl,rfl⟩ | ⟨rfl,tail,order⟩
      · exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨rfl,tail,by simp [tickets] at order ⊢; exact order⟩
    | escape _ _ _ st =>
      cases fixed_deterministic st (Single.fixed rfl edge)
      cases rest with
      | cons step => cases step
      | refl =>
        cases eq
        exact .inr ⟨rfl,_,rfl⟩

/-- A constructor throw starts cleanup with exactly the reversed adoptions.
All still-constructing ancestors are absent. The failed object's own
pending registration in the continuation is bypassed by propagation. -/
theorem LifetimeInvariant.failure {a : Addr} {fn : String}
    (h : LifetimeInvariant p w (.live (.throwValue i .int :: .drop :: .endCall fn .void ::
      .drop :: .register d (.loc a) :: k) vs m))
    (step : Step p mode (.live (.throwValue i .int :: .drop :: .endCall fn .void ::
      .drop :: .register d (.loc a) :: k) vs m) t) :
    ∃ q b ex rest out, Pending m q ∧ w = (tickets q.reverse).map Event.adopted ∧
      (∀ x ∈ q, x.ticket.Eligible m) ∧
      m.blocks[a.block]? = some (some b) ∧ b.phase = .constructing ∧
      (∀ j c, m.blocks[j]? = some (some c) → c.phase ≠ .live → j ∉ ids q) ∧
      t = .live (.propagate ex :: .drop :: .endCall fn .void :: .drop ::
        .register d (.loc a) :: k) rest out ∧ Safe p true q t := by
  cases h with
  | active safe hist =>
    cases safe with
    | silent _ _ _ quiet _ => contradiction
    | escape _ _ cur _ =>
      obtain ⟨_,_,eq,_⟩ := cur
      cases eq
    | fail pending _ cur st more =>
      cases fixed_deterministic st (Single.fixed rfl step)
      obtain ⟨_,_,_,_,_,eq,here,phase⟩ := cur
      cases eq
      cases hist with
      | building members =>
        exact ⟨_,_,_,_,_,pending,rfl,fun x mem => pending.eligible mem (members x mem),
          here,phase,fun _ _ hit inactive => pending.avoid hit (.inl inactive),rfl,more⟩

/-- A throw at the end of a destructor body has a suspended propagation
outside that call. It terminates in one step, before any other dispatch. -/
theorem LifetimeInvariant.escape {a : Addr}
    (h : LifetimeInvariant p w (.live (.throwValue i .int :: .drop :: .endCall d .void ::
      .drop :: .destroyMembers (.loc a) :: k) vs m))
    (step : Step p mode (.live (.throwValue i .int :: .drop :: .endCall d .void ::
      .drop :: .destroyMembers (.loc a) :: k) vs m) t) :
    t = .final abort ∧ ∀ ex, EscapesCleanup ex k := by
  cases h with
  | active safe _ =>
    cases safe with
    | silent _ _ _ quiet _ => contradiction
    | fail _ _ cur _ _ =>
      obtain ⟨_,_,_,_,_,eq,_⟩ := cur
      cases eq
    | escape _ _ cur st =>
      obtain ⟨_,_,eq,_,_,esc⟩ := cur
      cases eq
      exact ⟨(fixed_deterministic st (Single.fixed rfl step)).symm, esc⟩

theorem LifetimeInvariant.exit (h : LifetimeInvariant p w (.live [] vs m)) : NoRecords m := by
  cases h with
  | active safe _ =>
    cases safe with
    | silent _ _ _ quiet _ => exact quiet

private theorem returning_methods {table : List Class} {n : String}
    (ok : ∀ c ∈ table, c.escape = false) (fn ty : String) (e : Effect) :
    method fn ty (dbody e true) ∉ (program table n).funcs := by
  intro mem
  simp only [program, List.mem_cons, List.mem_append, List.mem_map] at mem
  rcases mem with main | write | ⟨c,_,ctor⟩ | ⟨c,inTable,dtor⟩
  · cases main
  · cases write
  · have body := congrArg Func.body ctor
    cases fields : c.members <;> simp [Class.construct, method, Class.body, fields, init, dbody, effects] at body
  · have body := congrArg Func.body dtor
    simp [Class.destruct, method, dbody, throwStmt, ok c inTable] at body

theorem Safe.normal {phase q} (h : Safe p phase q s)
    (returns : ∀ fn ty e, method fn ty (dbody e true) ∉ p.funcs) {o : Outcome}
    (run : Walk p mode s w (.final o)) : o = .normal 0 := by
  have path : ∃ v, Walk p .fixed s v (.final (.normal 0)) := by
    clear run
    induction h with
    | done => exact ⟨_,.refl⟩
    | escape _ _ cur _ =>
      obtain ⟨_,_,_,_,⟨_,_,hit⟩,_⟩ := cur
      exact (returns _ _ _ (List.mem_of_find?_eq_some hit)).elim
    | silent _ st _ _ _ ih | adopt _ _ _ _ st _ _ _ ih | publish _ _ _ _ st _ _ ih
    | fail _ _ _ st _ ih | enter _ _ st _ _ _ ih =>
      obtain ⟨_,tail⟩ := ih
      exact ⟨_, .cons st tail⟩
  exact (h.unique run path.choose_spec).2

/-- Locally caught exceptions are allowed, including during rollback.
Only the final throw in a destructor must be absent. -/
theorem check_normal {table : List Class} {n : String} {o : Outcome}
    (accepted : check table n = some p) (returns : ∀ c ∈ table, c.escape = false)
    (run : Walk p mode (initial p) w (.final o)) :
    o = .normal 0 ∧ ∃ members root seen, CleanupOrder members root seen [] w := by
  have h := check_sound accepted
  have eq := check_program accepted
  subst p
  have ok := h.safe.normal (returning_methods returns) run
  obtain ⟨_,_,_,_,order,stop⟩ := h.rollback run
  refine ⟨ok,?_⟩
  rcases stop with ⟨_,rfl⟩ | rfl
  · exact ⟨_,_,_,order⟩
  · contradiction

end Theseus.Lifetime
