import Theseus.LedgerExit

/-! Project the given history onto one root. Declarations and automatic
entries are delimiters. The projection between them records every
reservation, entry, publication, explicit destruction and retirement.
A reserved generation can fail without beginning construction. -/
namespace Theseus.Ledger
open RollbackTrace

def Event.subject : Event → Option Addr
  | .adopted _ | .registered _ true => none
  | .registered t false | .automatic t => some t.addr
  | .explicit a _ | .reserved a _ | .started a _ | .published a _ | .retired a _ => some a

def rootEvent (a : Addr) (e : Event) : Bool := decide (e.subject = some a)

/-- Legal changes in a retained lexical slot, independent of other
objects, member events and the amount of computation between changes. -/
inductive Change (a : Addr) : Nat → Phase → Event → Nat → Phase → Prop where
  | destroy : Change a g .live (.explicit a g) g .destroying
  | finish : Change a g .destroying (.retired a g) g .ended
  | reserve : Change a g .ended (.reserved a (g+1)) (g+1) .reserved
  | argumentsFailed : Change a g .reserved (.retired a g) g .ended
  | start : Change a g .reserved (.started a g) g .constructing
  | constructorFailed : Change a g .constructing (.retired a g) g .ended
  | commit : Change a g .constructing (.published a g) g .live

inductive Protocol (a : Addr) : Nat → Phase → List Event → Nat → Phase → Prop where
  | refl : Protocol a g ph [] g ph
  | cons : Change a g ph e j q → Protocol a j q es k r → Protocol a g ph (e :: es) k r

variable {a : Addr} {g j k : Nat} {ph q f : Phase} {w v : List Event} {e : Event}
  {b c : Book} {r s : Root} {xs ls rs : List Root} {ms : List Ticket} {u : Option Ticket}

theorem Protocol.trans (h : Protocol a g ph w j q) (t : Protocol a j q v k f) :
    Protocol a g ph (w ++ v) k f := by
  induction h with
  | refl => exact t
  | cons step _ ih => exact .cons step (ih t)

theorem Protocol.count (h : Protocol a g ph w j q) :
    j = g + reservations w a := by
  induction h with
  | refl => rfl
  | cons step _ ih =>
    cases step <;> simp [reservations,Event.reservation] at ih ⊢ <;> omega

private structure Link (r : Root) (e : Event) (s : Root) : Prop where
  addr : s.ticket.addr = r.ticket.addr
  name : s.ticket.dtor = r.ticket.dtor
  part : Protocol r.ticket.addr r.ticket.generation r.phase
    ([e].filter (rootEvent r.ticket.addr)) s.ticket.generation s.phase

private theorem quiet (h : e.subject ≠ some r.ticket.addr) : Link r e r := by
  refine ⟨rfl,rfl,?_⟩
  simp [rootEvent,h]
  exact .refl

private def Links (ys : List Root) (e : Event) (xs : List Root) :=
  (∀ r ∈ ys, (∃ s ∈ xs, Link r e s) ∨ (e = .automatic r.ticket ∧ r.phase = .live)) ∧
  (∀ s ∈ xs, (∃ r ∈ ys, Link r e s) ∨
    (e = .registered s.ticket false ∧ s.phase = .live ∧ s.ticket.generation = 0))

private theorem unchanged (h : ∀ r ∈ xs, e.subject ≠ some r.ticket.addr) :
    Links xs e xs :=
  ⟨fun r m => .inl ⟨r,m,quiet (h r m)⟩,fun r m => .inl ⟨r,m,quiet (h r m)⟩⟩

private theorem focus (nd : (keys (ls ++ r :: rs)).Nodup)
    (subject : e.subject = some r.ticket.addr)
    (addr : s.ticket.addr = r.ticket.addr) (name : s.ticket.dtor = r.ticket.dtor)
    (step : Change r.ticket.addr r.ticket.generation r.phase e s.ticket.generation s.phase) :
    Links (ls ++ r :: rs) e (ls ++ s :: rs) := by
  have change : Link r e s := by
    refine ⟨addr,name,?_⟩
    simp [rootEvent,subject]
    exact .cons step .refl
  have skip : ∀ t ∈ ls ++ rs, Link t e t := by
    simp only [keys,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
    intro t ht
    apply quiet
    rw [subject]
    intro eq
    rcases List.mem_append.mp ht with l | r'
    · exact nd.2.2 _ (List.mem_map.mpr ⟨_,l,rfl⟩) _ (.head _) (Option.some.inj eq).symm
    · exact nd.2.1.1 (List.mem_map.mpr ⟨_,r',(Option.some.inj eq).symm⟩)
  constructor <;> intro t ht <;> left <;>
    simp only [List.mem_append,List.mem_cons] at ht ⊢ <;>
    rcases ht with l | rfl | right
  all_goals first
    | exact ⟨_,.inr (.inl rfl),change⟩
    | exact ⟨_,.inl l,skip _ (List.mem_append_left _ l)⟩
    | exact ⟨_,.inr (.inr right),skip _ (List.mem_append_right _ right)⟩

private theorem links (step : Move b e xs ms u) (nd : (keys b.roots).Nodup) :
    Links b.roots e xs := by
  cases step with
  | temp | adopt => exact unchanged (by simp [Event.subject])
  | endOther other | pop _ _ other =>
    exact unchanged fun t ht eq => other _ ht (Option.some.inj eq).symm
  | @fresh t gen _ fresh _ =>
    have idle : ∀ r ∈ b.roots, Link r (.registered t false) r :=
      fun r m => quiet fun eq => fresh r m (Option.some.inj eq).symm
    refine ⟨fun r m => .inl ⟨r,.tail _ m,idle _ m⟩,?_⟩
    intro s m
    rcases List.mem_cons.mp m with rfl | old
    · exact .inr ⟨rfl,rfl,gen⟩
    · exact .inl ⟨_,old,idle _ old⟩
  | @exit rs r _ _ eq ph =>
    rw [eq] at nd ⊢
    have idle : ∀ s ∈ xs, Link s (.automatic r.ticket) s :=
      fun s m => quiet fun eq => (List.nodup_cons.mp nd).1
        (List.mem_map.mpr ⟨_,m,(Option.some.inj eq).symm⟩)
    refine ⟨?_,fun s m => .inl ⟨_,.tail _ m,idle _ m⟩⟩
    intro s m
    rcases List.mem_cons.mp m with rfl | old
    · exact .inr ⟨rfl,ph⟩
    · exact .inl ⟨_,old,idle _ old⟩
  | destroy eq ph | reserve eq ph | start eq ph | publish eq ph | retire eq ph =>
    rw [eq] at nd ⊢
    refine focus nd rfl rfl rfl ?_
    first
    | (rw [ph]; constructor)
    | (rcases ph with h | h | h <;> rw [h] <;> constructor)

/-- Recover the real registration at generation zero, and the exact
sequence of changes since that registration, even at a failed attempt. -/
theorem replay_since_registration (past : replay empty w = some b) (mem : r ∈ b.roots) :
    ∃ pre mid, w = pre ++ Event.registered ⟨r.ticket.addr,0,r.ticket.dtor⟩ false :: mid ∧
      Protocol r.ticket.addr 0 .live (mid.filter (rootEvent r.ticket.addr))
        r.ticket.generation r.phase := by
  refine (replay_induction (fun w b => (keys b.roots).Nodup ∧ ∀ r ∈ b.roots, ∃ pre mid,
    w = pre ++ Event.registered ⟨r.ticket.addr,0,r.ticket.dtor⟩ false :: mid ∧
      Protocol r.ticket.addr 0 .live (mid.filter (rootEvent r.ticket.addr))
        r.ticket.generation r.phase) ?_ ?_ past).2 r mem
  · simp [empty,keys]
  rintro w b e c ⟨nd,ih⟩ step
  refine ⟨(post_sound step).1.distinct nd,?_⟩
  intro s hs
  rcases (links (post_sound step).1 nd).2 s hs with ⟨r,mem,link⟩ | ⟨eq,ph,gen⟩
  · obtain ⟨pre,mid,rfl,prev⟩ := ih _ mem
    refine ⟨pre,mid ++ [e],?_,?_⟩
    · rw [link.addr,link.name,List.append_assoc]; rfl
    · rw [link.addr,List.filter_append]
      exact prev.trans link.part
  · refine ⟨w,[],?_,?_⟩
    · rw [eq,← gen]
    · rw [ph,gen]; exact .refl

/-- On a normal run no intermediate phase is a valid stopping point.
The automatic entry uses the original name and the final live generation. -/
theorem replay_to_exit {n : Int} (past : replay empty w = some b) (mem : r ∈ b.roots)
    (rest : replay b v = some c) (ok : valid c (.final (.normal n)) = true) :
    ∃ mid post last, v = mid ++ Event.automatic ⟨r.ticket.addr,last,r.ticket.dtor⟩ :: post ∧
      Protocol r.ticket.addr r.ticket.generation r.phase
        (mid.filter (rootEvent r.ticket.addr)) last .live := by
  induction v generalizing w b r with
  | nil =>
    change some b = some c at rest
    cases rest
    rw [(valid_normal ok).1] at mem
    contradiction
  | cons e v ih =>
    obtain ⟨d,step,tail⟩ := Option.bind_eq_some_iff.mp rest
    rcases (links (post_sound step).1 (replay_distinct past)).1 _ mem with
      ⟨s,ms,link⟩ | ⟨rfl,ph⟩
    · have prior : replay empty (w ++ [e]) = some d := by
        rw [replay_append,past]; simp [replay,step]
      obtain ⟨mid,last,g,rfl,path⟩ := ih prior ms tail
      rw [link.addr,link.name] at *
      exact ⟨e :: mid,last,g,rfl,by
        rw [show e :: mid = [e] ++ mid from rfl,List.filter_append]
        exact link.part.trans path⟩
    · exact ⟨[],v,r.ticket.generation,rfl,by rw [ph]; exact .refl⟩

end Theseus.Ledger

namespace Theseus.Ledger

/-- Exhaustive inversion of a gap on a normally completing path.
Either failure leaves exactly the next gap. A successful attempt
may itself be followed by more explicit destructions. -/
theorem Protocol.retry (h : Protocol a g .ended w j .live) :
    ∃ tail, (w = .reserved a (g+1) :: .retired a (g+1) :: tail ∧
              Protocol a (g+1) .ended tail j .live) ∨
      (w = .reserved a (g+1) :: .started a (g+1) :: .retired a (g+1) :: tail ∧
              Protocol a (g+1) .ended tail j .live) ∨
      (w = .reserved a (g+1) :: .started a (g+1) :: .published a (g+1) :: tail ∧
              Protocol a (g+1) .live tail j .live) := by
  cases h with
  | cons first rest =>
    cases first
    cases rest with
    | cons arg more =>
      cases arg with
      | argumentsFailed => exact ⟨_,.inl ⟨rfl,more⟩⟩
      | start =>
        cases more with
        | cons ctor after =>
          cases ctor with
          | constructorFailed => exact ⟨_,.inr (.inl ⟨rfl,after⟩)⟩
          | commit => exact ⟨_,.inr (.inr ⟨rfl,after⟩)⟩

theorem Protocol.finish (h : Protocol a g .destroying w j .live) :
    ∃ tail, w = .retired a g :: tail ∧ Protocol a g .ended tail j .live ∧ g < j := by
  cases h with
  | cons stop rest =>
    cases stop
    refine ⟨_,rfl,rest,?_⟩
    cases rest with
    | cons first more =>
      cases first
      have := more.count
      omega

end Theseus.Ledger

namespace Theseus.CoreLife
open Ledger

variable {p : Program} {s t : State} {w v : List Event} {n : Int}
  {id name : String} {i : Info} {m : Memory} {k : Code} {vs : Stack}

/-- The prefix result applies also to executions that later terminate
during cleanup. Only the exit conclusion needs a normal continuation. -/
theorem Accepted.root_protocol (h : Accepted p) (path : Walk p .all (initial p) w s) :
    ∃ b, Invariant w s b ∧ ∀ r ∈ b.roots,
      (∃ pre mid, w = pre ++ Event.registered ⟨r.ticket.addr,0,r.ticket.dtor⟩ false :: mid ∧
        Protocol r.ticket.addr 0 .live (mid.filter (rootEvent r.ticket.addr))
          r.ticket.generation r.phase) ∧
      ∀ {v n}, Walk p .all s v (.final (.normal n)) →
        ∃ mid post last, v = mid ++ Event.automatic ⟨r.ticket.addr,last,r.ticket.dtor⟩ :: post ∧
          Protocol r.ticket.addr r.ticket.generation r.phase
            (mid.filter (rootEvent r.ticket.addr)) last .live := by
  obtain ⟨b,inv,_⟩ := h.safety path
  refine ⟨b,inv,fun r mem => ⟨replay_since_registration inv.history mem,?_⟩⟩
  intro v n suffix
  obtain ⟨_,last,_⟩ := h.safety (path.trans suffix)
  have rest := last.history
  rw [replay_append,inv.history] at rest
  exact replay_to_exit inv.history mem rest last.valid

/-- Start at a real explicit destructor instruction. No supplied owner,
prior history classification, count or successful attempt is needed. -/
theorem Accepted.explicit_protocol (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.eval (.endClass i id name) :: k) vs m))
    (step : Step p .all (.live (.eval (.endClass i id name) :: k) vs m) t)
    (suffix : Walk p .all t v (.final (.normal n))) :
    ∃ a g d pre mid u z last tail, m.lookup id = .ok (.loc a) ∧
      w = pre ++ Event.registered ⟨a,0,d⟩ false :: mid ∧
      Protocol a 0 .live (mid.filter (rootEvent a)) g .live ∧
      SamePosition w (.live (.eval (.endClass i id name) :: k) vs m) t
        (.explicit a g) a g .live g .destroying ∧
      v = u ++ Event.automatic ⟨a,last,d⟩ :: z ∧
      u.filter (rootEvent a) = .retired a g :: tail ∧
      Protocol a g .ended tail last .live ∧ g < last ∧ last = g + reservations tail a := by
  obtain ⟨key,old,_,_,_,_,lookup,_,_,_,_,_,_,_,_,pos⟩ := h.explicit path step
  have position := pos
  obtain ⟨obs,_,b,c,ls,rs,d,ms,ms',prior,next,left,right⟩ := pos
  have before : (⟨⟨key.addr,old.generation,d⟩,.live,ms⟩ : Root) ∈ b.roots := by
    rw [left]; exact List.mem_append_right _ (.head _)
  have after : (⟨⟨key.addr,old.generation,d⟩,.destroying,ms'⟩ : Root) ∈ c.roots := by
    rw [right]; exact List.mem_append_right _ (.head _)
  obtain ⟨pre,mid,hist,early⟩ := replay_since_registration prior.history before
  obtain ⟨_,endInv,_⟩ := h.safety ((path.trans (.single step)).trans suffix)
  have rest := endInv.history
  rw [obs,replay_append,next.history] at rest
  obtain ⟨u,z,last,late,pth⟩ := replay_to_exit next.history after rest endInv.valid
  obtain ⟨tail,word,protocol,growth⟩ := pth.finish
  exact ⟨_,_,_,pre,mid,u,z,last,tail,lookup,hist,early,position,late,word,
    protocol,growth,protocol.count⟩

end Theseus.CoreLife
