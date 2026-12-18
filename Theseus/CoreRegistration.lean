import Theseus.CoreBoundary

/-! A pending registration has two exits. On success we recover the
actual temporary or lexical action. Propagation discards that instruction
and starts the completed fields in reverse order, without calling the
incomplete constructor's own destructor. -/
namespace Theseus.CoreLife
open Ledger Memory

variable {p : Program} {m : Memory} {k : Code} {vs : Stack} {a : Addr} {w : List Event}
  {t : State} {d : String} {obj : Value} {x : Block} {ex : ExceptionObject}

private theorem guarded (ok : atRegister m d obj = true) :
    ∃ a x s ss, obj = .loc a ∧ m.scopes = s :: ss ∧ d.isEmpty = false ∧ a.index = 0 ∧
      m.blocks[a.block]? = some (some x) ∧ Lifetime.IsRecord x ∧ x.phase = .constructing := by
  cases obj <;> try contradiction
  simp [atRegister, Option.any_eq_true, Option.join_eq_some_iff] at ok
  obtain ⟨⟨⟨scopes,name⟩,idx⟩,x,hx,ty,ph⟩ := ok
  cases hs : m.scopes with
  | nil => simp [hs] at scopes
  | cons s ss => exact ⟨_,_,_,_,rfl,rfl,by simpa using name,idx,hx,ty,ph⟩

theorem Accepted.registration (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.register d obj :: k) vs m))
    (step : Step p .all (.live (.register d obj :: k) vs m) t) :
    ∃ a x out b c, obj = .loc a ∧ a.index = 0 ∧ d.isEmpty = false ∧
      m.blocks[a.block]? = some (some x) ∧ x.phase = .constructing ∧
      t = .live k (.loc a :: vs) out ∧
      out.blocks[a.block]? = some (some {x with phase := .live, scalarPrefix := none}) ∧
      out.actions.head? = some (d,.loc a) ∧
      let q : RollbackTrace.Ticket := ⟨a,x.generation,d⟩
      let e := Event.registered q (x.storage == .member)
      observe (.live (.register d obj :: k) vs m) t = [e] ∧
      replay empty w = some b ∧ b.pending = none ∧ Invariant (w ++ [e]) t c ∧
      ((x.storage = .auto ∧ Owned.Root out a.block ∧ x.generation = 0 ∧
        (∀ r ∈ b.roots, r.ticket.addr ≠ a) ∧
        c.roots = ⟨q,.live,b.members⟩ :: b.roots ∧ c.members = []) ∨
       (x.storage = .member ∧ c.roots = b.roots ∧ c.members = b.members ∧
        c.pending = some q ∧ Temporary out q)) := by
  obtain ⟨b,prior,all⟩ := h.safety run
  obtain ⟨a,x,s,ss,rfl,hs,name,idx,hx,ty,ph⟩ :=
    guarded (m := m) (d := d) (obj := obj) prior.current.2.2.1
  obtain ⟨c,_,after⟩ := all _ step
  cases step
  have node := prior.current.1 _ _ hx (.inl ty)
  obtain ⟨_,found,head⟩ := registration_spec hs hx ph node.nz idx d
  let q : RollbackTrace.Ticket := ⟨a,x.generation,d⟩
  have obs : observe (.live (.register d (.loc a) :: k) vs m)
      (.live k (.loc a :: vs) (m.onExit d (.loc a))) =
      [.registered q (x.storage == .member)] := by
    change (match (m.onExit d (.loc a)).blocks[a.block]? with
      | some (some y) => [Event.registered ⟨a,y.generation,d⟩ (y.storage == Storage.member)]
      | _ => []) = _
    rw [found]
  rw [obs] at after
  obtain ⟨_,prev,mv⟩ := replay_snoc after.history
  rw [prior.history] at prev
  cases prev
  have act := (post_sound mv).1
  refine ⟨a,x,_,b,c,rfl,idx,name,hx,ph,rfl,found,head,obs,prior.history,?_⟩
  generalize er : c.roots = roots, em : c.members = members, ep : c.pending = pend at act
  rcases node.owner with ⟨auto,_⟩ | ⟨member,_⟩
  · rw [auto] at act
    cases act with
    | fresh gen pend distinct _ =>
      exact ⟨pend,after,.inl ⟨auto,⟨_,found,ty,auto⟩,gen,distinct,rfl,rfl⟩⟩
  · rw [member] at act
    cases act with
    | temp pend =>
      exact ⟨pend,after,.inr ⟨member,rfl,rfl,rfl,after.current.2.1.temporary _ ep⟩⟩

/-- The dispatch of an actual lifetime, whether explicit or automatic,
requires an earlier adoption, declaration or publication. -/
theorem Invariant.previously_issued {b : Book} {e : Event} {before after : List Event}
    (inv : Invariant w s b) (cut : w = before ++ e :: after)
    (entry : e.entry = some (a,g)) : (a,g) ∈ before.filterMap Event.issue := by
  have hist := inv.history
  rw [cut,← List.singleton_append,← List.append_assoc,replay_append] at hist
  obtain ⟨_,past,_⟩ := Option.bind_eq_some_iff.mp hist
  have mem : (a,g) ∈ (before ++ [e]).filterMap Event.entry := by
    rw [List.filterMap_append]
    exact List.mem_append.mpr (.inr (by simp [entry]))
  have issued := (replay_conservation past).mem_iff.mpr (List.mem_append.mpr (.inr mem))
  have none : e.issue = none := by cases e <;> first | rfl | contradiction
  simpa [none] using issued

private theorem children (node : Owned.Node m a.block x)
    (slot : m.blocks[a.block]? = some (some x)) :
    ∀ d v, (d,v) ∈ m.memberActions (.loc a) →
      ∃ y, v = .loc y ∧ a.block < y.block ∧ Lifetime.Contained m a.block y.block := by
  intro d v mem
  simp only [memberActions,slot,node.elements,fieldActions,List.mem_filterMap,List.mem_reverse] at mem
  obtain ⟨f,fld,act⟩ := mem
  simp [guard,Option.bind_eq_some_iff] at act
  obtain ⟨ref,y,bind,rest⟩ := act
  obtain ⟨z,_,hz,_,lt,_⟩ := node.children _ fld ref
  rw [bind] at hz
  cases hz
  refine ⟨_,?_,lt,.field slot ⟨_,fld,_,bind,ref,rfl⟩ .self⟩
  obtain ⟨child,_,rest⟩ := rest
  cases child with
  | none => contradiction
  | some c =>
    dsimp only at rest
    split at rest <;> try contradiction
    cases rest
    rfl

theorem Accepted.failed_constructor (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.propagate ex :: .register d obj :: k) vs m)) :
    ∃ a x, obj = .loc a ∧ m.blocks[a.block]? = some (some x) ∧ x.phase = .constructing ∧
      (∀ name v, (name,v) ∈ m.memberActions obj →
        ∃ y, v = .loc y ∧ a.block < y.block ∧ Lifetime.Contained m a.block y.block) ∧
      let next := (m.fieldActions x.fields).map fun (name,v) => Instr.destroy name v
      let dst := State.live (next ++ .endObject obj :: .propagate ex :: k) vs m
      Walk p .all (.live (.propagate ex :: .register d obj :: k) vs m) [] dst ∧
      SafeCut p w dst := by
  obtain ⟨_,prior,_⟩ := h.safety run
  obtain ⟨a,x,_,_,rfl,_,_,_,hx,ty,ph⟩ :=
    guarded (m := m) (d := d) (obj := obj) prior.current.2.2.1
  have node := prior.current.1 _ _ hx (.inl ty)
  refine ⟨a,x,rfl,hx,ph,children node hx,?_⟩
  have fields : m.memberActions (.loc a) = m.fieldActions x.fields := by
    simp [memberActions,hx,node.elements]
  rw [← fields]
  have pair : Walk p .all (.live (.propagate ex :: .register d (.loc a) :: k) vs m) []
        (.live (((m.memberActions (.loc a)).map fun (name,v) => Instr.destroy name v) ++
          .endObject (.loc a) :: .propagate ex :: k) vs m) :=
      .cons (.unwindCleanup (code := [.destroyMembers (.loc a)]) (rest := k) rfl)
        (.cons .destroyMembers .refl)
  exact ⟨pair,h.safety (by simpa using run.trans pair)⟩

end Theseus.CoreLife
