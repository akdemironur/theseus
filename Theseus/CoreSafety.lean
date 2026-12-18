import Theseus.CoreGrammar
import Theseus.OwnedFrame
import Theseus.LedgerOrder

/-! Prefix safety is a forward induction using only the unranked
verification conditions. The ledger is computed from the given past.
There is no continuation proof in the invariant. -/
namespace Theseus.CoreLife
open Ledger

variable {p : Program} {s t u : State} {w v : List Event} {b d : Book}
  {m n : Memory} {k l : Code} {vs us : Stack} {o : Outcome}

def Permitted : Outcome → Prop
  | .normal _ => True
  | .terminated msg => msg = "exception escaped cleanup during unwinding"
  | .fault _ => False

def LocalState (b : Book) : State → Prop
  | .live k _ m => Owned.Forest m ∧ Present b m ∧
      guardCode m k = true ∧ Owned.Rosters m b ∧
      (k = [] → ∀ (i : Nat) x, m.blocks[i]? = some (some x) → ¬Owned.Tracked x)
  | .final o => Permitted o ∧ ∀ z, o = .normal z →
      b.roots = [] ∧ b.members = [] ∧ b.pending = none

structure Invariant (w : List Event) (s : State) (b : Book) : Prop where
  history : replay empty w = some b
  valid : Ledger.valid b s = true
  current : LocalState b s
  lexical : b.roots.map Root.slot = w.foldl Ledger.lexical []
  distinct : (keys b.roots).Nodup
  generations : ∀ r ∈ b.roots, Current w r
  frozen : ∀ r ∈ b.roots, r.phase = .live → Captured w r
  reverseOrder : Chronological w b.members ∧
    ∀ r ∈ b.roots, r.phase = .live → Chronological w r.members
  accounting : (w.filterMap Event.issue).Perm (b.queue.map identityOf ++ w.filterMap Event.entry)
  unique : (w.filterMap Event.entry).Nodup

def Frame : State → State → Prop
  | .live _ _ m, .live _ _ n => Owned.Frame m n
  | _, _ => True

structure Transition (s t : State) (b d : Book) : Prop where
  frame : Frame s t
  layout : ∀ k vs m l us n, s = .live k vs m → t = .live l us n → Owned.Layout m n
  update : Ledger.update b s t = some d

private theorem state_sound (ok : site b s = true) (valid : Ledger.valid b s = true) :
    LocalState b s := by
  cases s with
  | live k vs m =>
    obtain ⟨heap,last⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨heap,lists⟩ := Bool.and_eq_true_iff.mp heap
    obtain ⟨heap,code⟩ := Bool.and_eq_true_iff.mp heap
    have fm := Owned.forest_sound heap
    refine ⟨fm,valid_live valid,code,Owned.rosters_sound fm lists,?_⟩
    rintro rfl i x e
    change (false || m.blocks.all _) = true at last
    simp only [Bool.false_or,Array.all_eq_true] at last
    obtain ⟨lt,atIndex⟩ := Array.getElem?_eq_some_iff.mp e
    have h := last i lt
    rw [atIndex] at h
    intro tr; simp [Owned.tracked_iff.mpr tr] at h
  | final o =>
    cases o with
    | fault f => contradiction
    | normal z => exact ⟨trivial,fun _ _ => valid_normal valid⟩
    | terminated msg => exact ⟨beq_iff_eq.mp ok,by simp⟩

private theorem invariant (past : replay empty w = some b)
    (ok : Point.ok checks ⟨s,b⟩ = true) : Invariant w s b := by
  obtain ⟨ok,val⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨past,val,state_sound ok val,replay_order past,replay_distinct past,
    replay_generation past,replay_frozen past,replay_chronological past,
    replay_conservation past,replay_unique past⟩

private theorem transition (edge : Point.next checks ⟨s,b⟩ t = some ⟨t,d⟩) :
    Transition s t b d := by
  obtain ⟨ok,next,_⟩ := next_iff.mp edge
  refine ⟨?_,?_,next⟩
  · cases s <;> cases t <;> first | trivial | exact Owned.frame_sound (Bool.and_eq_true_iff.mp ok).1
  · rintro k vs m l us n rfl rfl
    exact Owned.layout_sound (Bool.and_eq_true_iff.mp ok).2

variable {I : Point → Prop}

theorem initialization (rules : Stable checks p I) (entry : I (start p)) :
    Invariant [] (initial p) empty :=
  invariant rfl (rules _ entry).1

theorem preservation (rules : Stable checks p I)
    (label : I ⟨s,b⟩) (past : replay empty w = some b) (st : Step p .all s t) :
    ∃ d, I ⟨t,d⟩ ∧ Transition s t b d ∧ Invariant (w ++ observe s t) t d := by
  obtain ⟨⟨u,d⟩,edge,after⟩ := (rules _ label).2 t st
  have eq : u = t := (next_iff.mp edge).2.2
  subst u
  have move := transition edge
  refine ⟨_,after,move,invariant ?_ (rules _ after).1⟩
  rw [replay_append,past]
  exact move.update

private theorem forward (rules : Stable checks p I)
    (run : Walk p .all s v t) (atStart : I ⟨s,b⟩) (prior : replay empty w = some b) :
    ∃ d, I ⟨t,d⟩ ∧ replay empty (w ++ v) = some d := by
  induction run generalizing b w with
  | refl => exact ⟨_,atStart,by simpa⟩
  | cons step _ ih =>
    obtain ⟨_,next,_,cut⟩ := preservation rules atStart prior step
    rw [← List.append_assoc]
    exact ih next cut.history

/-- One result for the actual history and *every* legal next instruction,
even for a cut in argument evaluation or suspended propagation. -/
def SafeCut (p : Program) (w : List Event) (s : State) :=
  ∃ b, Invariant w s b ∧ ∀ t, Step p .all s t →
    ∃ d, Transition s t b d ∧ Invariant (w ++ observe s t) t d

theorem prefix_safety (rules : Stable checks p I) (entry : I (start p))
    (path : Walk p .all (initial p) w s) : SafeCut p w s := by
  obtain ⟨b,here,past⟩ := forward (w := []) rules path entry rfl
  rw [List.nil_append] at past
  refine ⟨b,invariant past (rules _ here).1,fun t st => ?_⟩
  obtain ⟨d,_,effect,good⟩ := preservation rules here past st
  exact ⟨d,effect,good⟩

theorem Accepted.safety (a : Accepted p) (path : Walk p .all (initial p) w s) :
    SafeCut p w s := by
  obtain ⟨_,entry,rules⟩ := a.code.stable
  exact prefix_safety rules entry path

theorem Accepted.reachable (a : Accepted p) (path : Reaches p .all (initial p) s) :
    ∃ w, Walk p .all (initial p) w s ∧ SafeCut p w s := by
  obtain ⟨w,h⟩ := of_reaches path
  exact ⟨w,h,a.safety h⟩

theorem Accepted.outcomes (a : Accepted p) (path : Walk p .all (initial p) w (.final o)) :
    (∃ z, o = .normal z ∧ (w.filterMap Event.issue).Perm (w.filterMap Event.entry) ∧
      (w.filterMap Event.issue).Nodup ∧ (w.filterMap Event.entry).Nodup) ∨
    o = .terminated "exception escaped cleanup during unwinding" := by
  obtain ⟨b,h,_⟩ := a.safety path
  cases o with
  | fault f => exact False.elim h.current.1
  | normal z => exact .inl ⟨z,rfl,replay_normal h.history h.valid⟩
  | terminated msg => exact .inr (congrArg Outcome.terminated h.current.1)

theorem Accepted.no_fault (a : Accepted p) (f : Fault) :
    ¬ Reaches p .all (initial p) (.final (.fault f)) := by
  intro bad
  obtain ⟨_,_,_,inv,_⟩ := a.reachable bad
  exact inv.current.1

theorem Accepted.frame (a : Accepted p)
    (path : Walk p .all (initial p) w (.live k vs m))
    (st : Step p .all (.live k vs m) (.live l us n)) :
    ∃ r, ∀ i, Owned.Root m i → i ≠ r → Owned.Preserved m n i := by
  obtain ⟨_,before,all⟩ := a.safety path
  obtain ⟨_,move,_⟩ := all _ st
  exact Owned.Frame.one_tree move.frame before.current.1

/-- Termination of execution, independently of the final outcome. -/
theorem Accepted.terminates (a : Accepted p) :
    Acc (fun t s => Step p .all s t) (initial p) := a.code.terminates

private theorem onward (acc : Acc (fun t s => Step p .all s t) s) (run : Reaches p .all s t) :
    Acc (fun t s => Step p .all s t) t := by
  induction run with
  | refl => exact acc
  | cons step _ ih => exact ih (acc.inv step)

private theorem finish (acc : Acc (fun t s => Step p .all s t) s) :
    ∃ v o, Walk p .all s v (.final o) := by
  induction acc with
  | intro s _ ih =>
    rcases progress p s with ⟨_,h⟩ | ⟨_,_,e⟩
    · cases h; exact ⟨_,_,.refl⟩
    · have st : Step p .all _ _ := step_sound e
      obtain ⟨_,_,run⟩ := ih _ st
      exact ⟨_,_,.cons st run⟩

theorem Accepted.extend (a : Accepted p) (path : Walk p .all (initial p) w s) :
    ∃ v o, Walk p .all s v (.final o) ∧ Permitted o := by
  obtain ⟨v,o,run⟩ := finish (onward a.terminates path.reaches)
  obtain ⟨_,h,_⟩ := a.safety (path.trans run)
  exact ⟨v,o,run,h.current.1⟩

theorem lifetime_safety (accepted : Accepted p) :
    Declarative p ∧
    (∀ {w s}, Walk p .all (initial p) w s → SafeCut p w s) ∧
    (∀ f, ¬Reaches p .all (initial p) (.final (.fault f))) ∧
    Acc (fun t s => Step p .all s t) (initial p) ∧
    (∃ w o, Walk p .all (initial p) w (.final o) ∧ Permitted o) :=
  ⟨accepted.declarative,accepted.safety,accepted.no_fault,accepted.terminates,accepted.extend .refl⟩

end Theseus.CoreLife
