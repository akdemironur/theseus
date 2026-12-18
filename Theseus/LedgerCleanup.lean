import Theseus.CoreSafety

/-! Relative order from an arbitrary cut to an arbitrary later cut.
Unrelated adoptions, declarations, explicit calls and repairs may
interleave. No restriction on the intervening list of events. -/
namespace Theseus.Ledger
open RollbackTrace

def ticketSlot (t : Ticket) := (t.addr,t.dtor)

def pendingEntries (v : List Event) (c : Book) :=
  v.filterMap Event.entry ++ c.queue.map identityOf

def pendingSlots (v : List Event) (c : Book) :=
  (v.filterMap Event.dispatch).map ticketSlot ++ c.roots.map Root.slot

/-- Lexical order counts automatic entries only. Per-tree order uses
lifetime identity, so it also covers explicit calls and replacement. -/
structure Ordered (b : Book) (v : List Event) (c : Book) : Prop where
  lexical : (b.roots.map Root.slot).Sublist (pendingSlots v c)
  active : (b.members.map identityOf).Sublist (pendingEntries v c)
  trees : ∀ r ∈ b.roots, (r.due.map identityOf).Sublist (pendingEntries v c)

variable {b c d : Book} {v w : List Event} {e : Event} {r : Root} {t : Ticket}
  {xs ls rs : List Root} {ms : List Ticket} {pen : Option Ticket}

private theorem append_member {α β : Type} (f : α → List β) {x : α} {xs : List α}
    (mem : x ∈ xs) : (f x).Sublist (xs.flatMap f) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  rw [List.flatMap_append,List.flatMap_cons]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

private theorem at_cut (b : Book) : Ordered b [] b := by
  refine ⟨.refl _,?_,fun r mem => ?_⟩
  · simp [pendingEntries, Book.queue]
  · have sub := (append_member Root.due mem).trans (List.sublist_append_right b.members _)
    exact sub.map identityOf

private theorem older {α : Type} {ys : List α} {f : Event → Option α} {zs : List α}
    (sub : ys.Sublist (v.filterMap f ++ zs)) :
    ys.Sublist ((e :: v).filterMap f ++ zs) := by
  cases eq : f e with
  | none => simpa [eq] using sub
  | some x => simpa [eq] using sub.cons x

private theorem slots (step : Move b e xs ms pen)
    (tail : (xs.map Root.slot).Sublist (pendingSlots v c)) :
    (b.roots.map Root.slot).Sublist (pendingSlots (e :: v) c) := by
  cases step with
  | temp | adopt | endOther => exact tail
  | fresh => exact (List.sublist_cons_self _ _).trans tail
  | destroy eq | reserve eq | start eq | publish eq | retire eq =>
    simp [eq,Root.slot] at tail ⊢
    exact tail
  | pop => exact tail.cons _
  | exit _ _ eq =>
    rw [eq,List.map_cons]
    exact tail.cons_cons _

private theorem keep {y : Root} (mem : r ∈ ls ++ y :: rs)
    (same : (y.due.map identityOf).Sublist (pendingEntries (e :: v) c))
    (rest : ∀ t ∈ ls ++ rs, (t.due.map identityOf).Sublist (pendingEntries v c)) :
    (r.due.map identityOf).Sublist (pendingEntries (e :: v) c) := by
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with l | rfl | r'
  · exact older (rest _ (List.mem_append_left _ l))
  · exact same
  · exact older (rest _ (List.mem_append_right _ r'))

private theorem move (step : Move b e xs ms pen)
    (tail : (ms.map identityOf).Sublist (pendingEntries v c))
    (trees : ∀ s ∈ xs, (s.due.map identityOf).Sublist (pendingEntries v c)) :
    (b.members.map identityOf).Sublist (pendingEntries (e :: v) c) ∧
    ∀ r ∈ b.roots, (r.due.map identityOf).Sublist (pendingEntries (e :: v) c) := by
  cases step with
  | temp | endOther => exact ⟨tail,trees⟩
  | adopt => exact ⟨(List.sublist_cons_self _ _).trans tail,trees⟩
  | fresh =>
    exact ⟨(List.sublist_cons_self _ _).trans (trees _ (.head _)),
      fun _ mem => trees _ (.tail _ mem)⟩
  | pop _ eq =>
    rw [eq,List.map_cons]
    exact ⟨tail.cons_cons _, fun _ mem => (trees _ mem).cons _⟩
  | exit _ nil eq ph =>
    rw [nil,eq]
    refine ⟨List.nil_sublist _,?_⟩
    intro s mem
    rcases List.mem_cons.mp mem with rfl | old
    · rw [Root.due,ite_eq_left ph,List.map_cons]
      exact tail.cons_cons _
    · exact (trees _ old).cons _
  | destroy eq ph nil =>
    rw [nil,eq]
    refine ⟨List.nil_sublist _,fun r mem => keep mem ?_ ?_⟩
    · rw [Root.due,ite_eq_left ph,List.map_cons]
      exact tail.cons_cons _
    · exact fun t m => trees _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (.tail _)))
  | publish eq ph =>
    rw [eq]
    refine ⟨(List.sublist_cons_self _ _).trans (trees _ (List.mem_append_right _ (.head _))),
      fun r mem => keep mem ?_ ?_⟩
    · simp [Root.due,ph]
    · exact fun t m => trees _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (.tail _)))
  | reserve eq ph nil | start eq ph nil | retire eq ph nil =>
    rw [nil,eq]
    refine ⟨List.nil_sublist _,fun r mem => keep mem ?_ ?_⟩
    · first | (rcases ph with h|h|h <;> simp [Root.due,h]) | simp [Root.due,ph]
    · exact fun t m => trees _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (.tail _)))

theorem replay_ordered (rest : replay b v = some c) : Ordered b v c := by
  induction v generalizing b with
  | nil =>
    change some b = some c at rest
    cases rest; exact at_cut _
  | cons e v ih =>
    obtain ⟨d,step,next⟩ := Option.bind_eq_some_iff.mp rest
    have order := ih next
    have mv := (post_sound step).1
    obtain ⟨members,trees⟩ := move mv order.active order.trees
    exact ⟨slots mv order.lexical,members,trees⟩

end Theseus.Ledger

namespace Theseus.CoreLife
open Ledger

variable {p : Program} {w v : List Event} {s t : State} {n : Int}

theorem Accepted.cleanup_order (a : Accepted p)
    (path : Walk p .all (initial p) w s) (part : Walk p .all s v t) :
    ∃ b c, Invariant w s b ∧ Invariant (w ++ v) t c ∧ Ordered b v c := by
  obtain ⟨b,inv,_⟩ := a.safety path
  obtain ⟨c,last,_⟩ := a.safety (path.trans part)
  have rest := last.history
  rw [replay_append,inv.history] at rest
  exact ⟨b,c,inv,last,replay_ordered rest⟩

/-- All obligations at the cut actually occur in relative order.
Root names track lexical positions through replacement. A live root's
due list includes its own entry followed by its frozen members. -/
theorem Accepted.normal_cleanup (a : Accepted p)
    (path : Walk p .all (initial p) w s) (part : Walk p .all s v (.final (.normal n))) :
    ∃ b, Invariant w s b ∧
      (b.roots.map Root.slot).Sublist ((v.filterMap Event.dispatch).map ticketSlot) ∧
      (b.members.map identityOf).Sublist (v.filterMap Event.entry) ∧
      ∀ r ∈ b.roots, (r.due.map identityOf).Sublist (v.filterMap Event.entry) := by
  obtain ⟨b,c,inv,last,order⟩ := a.cleanup_order path part
  obtain ⟨nil,empty',_⟩ := valid_normal last.valid
  refine ⟨b,inv,?_⟩
  simpa only [pendingSlots,pendingEntries,Book.queue,nil,empty',List.map_nil,List.flatMap_nil,
    List.append_nil] using And.intro order.lexical (And.intro order.active order.trees)

end Theseus.CoreLife
