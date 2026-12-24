import Theseus.MemberRollback
import Theseus.CoreSafety
import Theseus.LedgerCall

/-! Recover phase, identity and order at the actual instruction.
These inversions start from reachability, without assuming a particular
observer output, certified ticket or continuation. -/
namespace Theseus.CoreLife
open Ledger Memory
variable {p : Program} {m n : Memory} {k : Code} {vs : Stack} {a : Addr} {w : List Event}
  {i : Info} {t : State} {b c : Book} {d : String} {obj : Value} {f : Param}

theorem Accepted.after (h : Accepted p) (run : Walk p .all (initial p) w s)
    (step : Step p .all s t) : ∃ b, Invariant (w ++ observe s t) t b := by
  obtain ⟨_,_,next⟩ := h.safety run
  obtain ⟨_,_,inv⟩ := next _ step
  exact ⟨_,inv⟩

private theorem begin_live (start : m.beginDestruction obj = .ok n) :
    ∃ a x, obj = .loc a ∧ m.blocks[a.block]? = some (some x) ∧ x.phase = .live ∧
      n.blocks[a.block]? = some (some {x with phase := .destroying}) := by
  unfold beginDestruction at start
  split at start
  · rename_i a
    obtain ⟨x,here,_⟩ := bind_ok start
    unfold storageAt at here
    split at here <;> try contradiction
    split at here <;> try contradiction
    cases here
    rename_i slot
    have result := beginDestruction_spec slot start
    exact ⟨_,_,rfl,slot,result.1,result.2.2.2.1⟩
  · contradiction

private theorem invoke_dtor (named : d.isEmpty = false)
    (step : Step p .all (.live (.destroy d obj :: k) vs m) t)
    (ok : valid c t = true) :
    ∃ a x l out, obj = .loc a ∧ m.blocks[a.block]? = some (some x) ∧ x.phase = .live ∧
      t = .live l vs out ∧ out.blocks[a.block]? = some (some {x with phase := .destroying}) ∧
      observe (.live (.destroy d obj :: k) vs m) t =
        [.automatic ⟨a,x.generation,d⟩] := by
  cases step with
  | destroy dispatch =>
    cases dispatch with
    | missing => contradiction
    | ordinary =>
      simp only [destroyObject,named,Bool.false_eq_true,↓reduceIte] at ok ⊢
      split at ok <;> try contradiction
      rename_i t act
      obtain ⟨mid,begun,tail⟩ := bind_ok act
      obtain ⟨a,x,rfl,here,live,during⟩ := begin_live begun
      obtain ⟨_,_,entry⟩ := bind_ok tail
      obtain ⟨l,out,rfl,context⟩ := caller entry during
      have found := context.earlier during
      refine ⟨_,_,_,_,rfl,here,live,rfl,found,?_⟩
      have obs : RollbackTrace.observe (.live (.destroy d (.loc a) :: k) vs m)
          (.live l vs out) = [.entered ⟨a,x.generation,d⟩] := by
        simp [RollbackTrace.observe,here,found,live,named] <;> decide
      unfold observe
      rw [obs]
      rfl

/-- A named dispatch is either the head of the active member stack
or the newest lexical root in its latest published generation. -/
theorem Accepted.dispatch (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.destroy d obj :: k) vs m))
    (named : d.isEmpty = false)
    (step : Step p .all (.live (.destroy d obj :: k) vs m) t) :
    ∃ a x l out b c, obj = .loc a ∧ m.blocks[a.block]? = some (some x) ∧ x.phase = .live ∧
      t = .live l vs out ∧ out.blocks[a.block]? = some (some {x with phase := .destroying}) ∧
      let ticket : RollbackTrace.Ticket := ⟨a,x.generation,d⟩
      observe (.live (.destroy d obj :: k) vs m) t = [.automatic ticket] ∧
      replay empty w = some b ∧ Invariant (w ++ [.automatic ticket]) t c ∧
      (a,x.generation) ∉ w.filterMap Event.entry ∧
      ((b.members = ticket :: c.members ∧ c.roots = b.roots ∧ ticket.Eligible m) ∨
       (b.members = [] ∧ b.roots = ⟨ticket,.live,c.members⟩ :: c.roots ∧
        x.generation = reservations w a ∧ latest w a = some x.generation ∧
        Captured w ⟨ticket,.live,c.members⟩ ∧ Chronological w c.members)) := by
  obtain ⟨b,prior,all⟩ := h.safety run
  obtain ⟨c,_,after⟩ := all _ step
  obtain ⟨a,x,l,out,rfl,here,live,rfl,found,obs⟩ := invoke_dtor named step after.valid
  rw [obs] at after
  obtain ⟨u,hu,_,choice⟩ := replay_latest after.history
  rw [prior.history] at hu
  cases hu
  refine ⟨a,x,l,out,b,c,rfl,here,live,rfl,found,obs,prior.history,after,?_,?_⟩
  · have nd := after.unique
    rw [List.filterMap_append] at nd
    intro mem
    exact (List.nodup_append.mp nd).2.2 _ mem _ (.head _) rfl
  · rcases choice with ⟨head,roots⟩ | ⟨nil,head,gen,pub⟩
    · exact .inl ⟨head,roots,prior.current.2.1.ready _ (by rw [head]; exact .head _)⟩
    · have mem : (⟨⟨a,x.generation,d⟩,.live,c.members⟩ : Root) ∈ b.roots := by
        rw [head]; exact .head _
      exact .inr ⟨nil,head,gen,pub,prior.frozen _ mem rfl,prior.reverseOrder.2 _ mem rfl⟩

theorem Accepted.release (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.endObject (.loc ⟨r,0⟩) :: k) vs m))
    (root : Owned.Root m r)
    (st : Step p .all (.live (.endObject (.loc ⟨r,0⟩) :: k) vs m) t) :
    ∃ out, t = .live k vs out ∧
      (∀ j, Lifetime.Contained m r j → out.blocks[j]? = some none) ∧
      ∀ i, Owned.Root m i → i ≠ r → Owned.Preserved m out i := by
  obtain ⟨_,prior,next⟩ := h.safety run
  obtain ⟨_,move,_⟩ := next _ st
  cases st with
  | endObject result =>
    cases result with
    | nested found kind =>
      obtain ⟨_,slot,_,auto⟩ := root
      rw [slot] at found
      cases found
      rw [auto] at kind
      contradiction
    | release => exact ⟨_,rfl,Owned.Frame.release prior.current.1 root move.frame⟩

private theorem element_found {x : Block} (ok : m.element a = .ok x) :
    m.blocks[a.block]? = some (some x) ∧ a.index < x.size := by
  unfold element storageAt at ok
  split at ok
  · contradiction
  · rename_i lookup
    split at ok
    · cases ok
      refine ⟨?_,by assumption⟩
      split at lookup <;> try contradiction
      split at lookup <;> try contradiction
      cases lookup
      assumption
    · contradiction

/-- Even if the glvalue originated in a pointer saved before replacement,
the conversion must read the current, live cell. -/
theorem Accepted.read (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.cast i "LValueToRValue" :: k) (.loc a :: vs) m))
    (st : Step p .all (.live (.cast i "LValueToRValue" :: k) (.loc a :: vs) m) t) :
    ∃ x v, m.blocks[a.block]? = some (some x) ∧ cellPhase x a.index = .live ∧
      a.index < x.size ∧ m.load (.loc a) = .ok v ∧ t = .live k (v :: vs) m := by
  obtain ⟨b,after⟩ := h.after run st
  have ok := after.valid
  cases st
  change valid b (checked i (m.load (.loc a) >>= fun v => .ok (.live k (v :: vs) m))) = true at ok
  cases result : m.load (.loc a) with
  | error f => rw [result] at ok; cases f <;> contradiction
  | ok v =>
    have state : applyCast i "LValueToRValue" k (.loc a :: vs) m = .live k (v :: vs) m := by
      change checked i (m.load (.loc a) >>= fun v => .ok (.live k (v :: vs) m)) = _
      rw [result]; rfl
    unfold load at result
    split at result
    · contradiction
    · rename_i x el
      obtain ⟨found,bound⟩ := element_found el
      have live : cellPhase x a.index = .live := by
        apply Classical.byContradiction; intro bad
        cases hp : x.scalarPrefix.isSome <;> simp [accessFault,bad,hp] at result
      exact ⟨x,v,found,live,bound,rfl,state⟩

/-- Loading a subobject of a published automatic root sees the same
generation as both the lexical obligation and the reservation counter. -/
theorem Invariant.corresponding (h : Invariant w (.live k vs m) b)
    (mem : r ∈ b.roots) (ph : r.phase = .live)
    (path : Owned.Owns m r.ticket.addr.block a.block)
    (found : m.blocks[a.block]? = some (some x)) :
    x.generation = reservations w r.ticket.addr ∧
    latest w r.ticket.addr = some x.generation := by
  obtain ⟨⟨old,slot,_,_,gen,_⟩,_⟩ := h.current.2.1.roots _ mem
  obtain ⟨z,hz,ty,_⟩ := path.1
  rw [slot] at hz
  cases hz
  obtain ⟨_,hc,_,same⟩ := h.current.1.descendant path.2 slot (.inl ty)
  rw [found] at hc
  cases hc
  rw [same,gen]
  exact ⟨(h.generations _ mem).1,(h.generations _ mem).2 ph⟩


private theorem positive_index {parent child : Addr}
    (forest : Owned.Forest m) (ty : f.ty = .record name) (ref : f.isRef = false)
    (ok : m.initField (.loc parent) f (.loc child) = .ok n) :
    parent.block < child.block := by
  simp [Memory.initField,ty,ref] at ok
  conv at ok => lhs; whnf
  obtain ⟨owner,ho,tail⟩ := bind_ok ok
  obtain ⟨sub,hs,tail⟩ := bind_ok tail
  dsimp only at tail
  split at tail <;> try contradiction
  rename_i slot found
  split at tail <;> try contradiction
  split at tail <;> try contradiction
  split at tail <;> try contradiction
  rename_i test
  simp only [Bool.and_eq_true] at test
  have kind : sub.storage = .member := by
    have code := test.1.1.2
    cases eq : sub.storage <;> rw [eq] at code <;> first | rfl | contradiction
  obtain ⟨j,off,_,pos,lt,_⟩ := ((forest _ _ (element_found hs).1 (.inr kind)).owner.resolve_left
    (by simp [kind])).2
  have same := test.2
  rw [pos] at same
  simp at same
  exact same.1 ▸ lt

private theorem nonfault {f : Fault} (ok : valid b (checked i (.error f)) = true) : False := by
  cases f <;> contradiction

private theorem field_step (ty : f.ty = .record name) (ref : f.isRef = false)
    (st : Step p .all (.live (.initField i dest f :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ parent a rest out, fieldOwner m dest = .ok (.loc parent) ∧ vs = .loc a :: rest ∧
      m.initField (.loc parent) f (.loc a) = .ok out ∧ t = .live k rest out := by
  cases st
  unfold initializeField at ok ⊢
  cases vs with
  | nil => contradiction
  | cons v vs =>
    simp only [pop, Bind.bind, Except.bind] at ok ⊢
    cases hp : fieldOwner m dest with
    | error fault =>
      rw [hp] at ok
      exact (nonfault (i := i) (f := fault) ok).elim
    | ok obj =>
      rw [hp] at ok
      cases hx : m.initField obj f v with
      | error fault =>
        simp only [hx] at ok
        exact (nonfault (i := i) (f := fault) ok).elim
      | ok out =>
        have loc : ∃ p a, obj = .loc p ∧ v = .loc a := by
          simp [Memory.initField,ty,ref] at hx
          unfold adopt at hx
          split at hx <;> try contradiction
          split at hx <;> try contradiction
          exact ⟨_,_,rfl,rfl⟩
        obtain ⟨p,a,rfl,rfl⟩ := loc
        refine ⟨p,a,vs,out,rfl,rfl,hx,?_⟩
        simp [hx]
        rfl

theorem Accepted.transfer (h : Accepted p)
    (run : Walk p .all (initial p) w (.live (.initField i dest f :: k) vs m))
    (ty : f.ty = .record name) (ref : f.isRef = false)
    (st : Step p .all (.live (.initField i dest f :: k) vs m) t) :
    ∃ parent a rest out x slot d b c, fieldOwner m dest = .ok (.loc parent) ∧
      parent.block < a.block ∧ vs = .loc a :: rest ∧ t = .live k rest out ∧
      m.blocks[a.block]? = some (some x) ∧ x.phase = .live ∧ x.destructor = none ∧
      out.blocks[a.block]? = some (some {x with destructor := some d}) ∧
      PendingMember out slot d a ∧
      let ticket : RollbackTrace.Ticket := ⟨a,x.generation,d⟩
      observe (.live (.initField i dest f :: k) vs m) t = [.adopted ticket] ∧
      replay empty w = some b ∧ b.pending = some ticket ∧
      replay empty (w ++ [.adopted ticket]) = some c ∧ c.pending = none ∧
      c.members = ticket :: b.members ∧ ticket.Eligible out := by
  obtain ⟨b,before,all⟩ := h.safety run
  obtain ⟨c,_,after⟩ := all _ st
  obtain ⟨p,a,rest,out,owner,rfl,init,rfl⟩ := field_step ty ref st after.valid
  have lt := positive_index before.current.1 ty ref init
  obtain ⟨_,slot,x,d,_,_,_,here,live,none,now,due⟩ := adopted_pending ty ref (Nat.ne_of_lt lt) init
  let ticket : RollbackTrace.Ticket := ⟨a,x.generation,d⟩
  have obs : observe (.live (.initField i dest f :: k) (.loc a :: rest) m)
      (.live k rest out) = [.adopted ticket] := by
    unfold observe
    simp only [RollbackTrace.observe,ty,ref,now]
    rfl
  rw [obs] at after
  obtain ⟨_,prior,step⟩ := replay_snoc after.history
  rw [before.history] at prior
  cases prior
  have move := (post_sound step).1
  generalize er : c.roots = roots, em : c.members = members, ep : c.pending = pend at move
  cases move with
  | adopt temp =>
    exact ⟨p,a,rest,out,x,slot,d,b,c,owner,lt,rfl,rfl,here,live,none,now,due,obs,
      before.history,temp,after.history,ep,em,after.current.2.1.ready _ (by rw [em]; exact .head _)⟩

end Theseus.CoreLife
