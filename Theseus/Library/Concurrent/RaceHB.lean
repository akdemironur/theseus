import Theseus.Library.Concurrent.Race

/-! Happens-before on occurrences. Distinct positions remain distinct even
for two successive accesses by the same worker. All ordinary accesses to
the common footprint are conservatively treated as potentially conflicting. -/
namespace Theseus.Library.Concurrent.Race

def Event.actor : Event → Option Bool
  | .lock t | .access t | .unlock t => some t
  | _ => none

def Event.ordinary : Event → Prop
  | .before | .access _ | .after => True
  | _ => False

def Occurs (h : List Event) (i : Nat) (e : Event) := h[i]? = some e

/-- Start and join include the first and last sequencing chains of the
worker. Every earlier release synchronizes with a later acquisition on
the single mutex. -/
inductive Synchronizes : Event → Event → Prop
  | start {t e} : e.actor = some t → Synchronizes (.start t) e
  | join {t e} : e.actor = some t → Synchronizes e (.join t)
  | lock {t u} : Synchronizes (.unlock t) (.lock u)

inductive HB (h : List Event) : Nat → Nat → Prop
  | step {i j e f} : Occurs h i e → Occurs h j f → i < j →
    (e.actor = f.actor ∨ Synchronizes e f) → HB h i j
  | trans {i j k} : HB h i j → HB h j k → HB h i k

def Conflict (e f : Event) := e.ordinary ∧ f.ordinary ∧ e.actor ≠ f.actor

def DataRace (h : List Event) : Prop :=
  ∃ i j e f, Occurs h i e ∧ Occurs h j f ∧ Conflict e f ∧ ¬HB h i j ∧ ¬HB h j i

def Ordered (h : List Event) : Prop :=
  ∀ i j e f, Occurs h i e → Occurs h j f → i < j → e.ordinary → f.ordinary → HB h i j

variable {h : List Event} {s s' : Control} {e f : Event} {i j : Nat} {t u : Bool}

theorem Occurs.bound (seen : Occurs h i e) : i < h.length :=
  (List.getElem?_eq_some_iff.mp seen).choose

theorem Occurs.last : Occurs (h ++ [e]) h.length e := List.getElem?_concat_length

theorem Occurs.keep (seen : Occurs h i e) : Occurs (h ++ [f]) i e :=
  (List.getElem?_append_left seen.bound).trans seen

theorem Occurs.prev (seen : Occurs (h ++ [f]) i e) :
    Occurs h i e ∨ (i = h.length ∧ e = f) := by
  by_cases past : i < h.length
  · exact .inl ((List.getElem?_append_left past).symm.trans seen)
  have bound := seen.bound
  simp only [List.length_append,List.length_cons,List.length_nil] at bound
  have eq : i = h.length := by omega
  subst i
  exact .inr ⟨rfl,Option.some.inj (seen.symm.trans List.getElem?_concat_length)⟩

theorem HB.lt (edge : HB h i j) : i < j := by
  induction edge with
  | step _ _ lt _ => exact lt
  | trans _ _ ih jh => exact Nat.lt_trans ih jh

theorem HB.keep (edge : HB h i j) : HB (h ++ [f]) i j := by
  induction edge with
  | step x y lt reason => exact .step x.keep y.keep lt reason
  | trans _ _ ih jh => exact .trans ih jh

/-- A remembered occurrence, already ordered after the access at i. -/
def Via (h : List Event) (i : Nat) (e : Event) : Prop :=
  ∃ j, Occurs h j e ∧ HB h i j

theorem Occurs.link (seen : Occurs h i e) (reason : e.actor = f.actor ∨ Synchronizes e f) :
    HB (h ++ [f]) i h.length := .step seen.keep .last seen.bound reason

theorem Occurs.via (seen : Occurs h i e) (reason : e.actor = f.actor ∨ Synchronizes e f) :
    Via (h ++ [f]) i f := ⟨_,.last,seen.link reason⟩

theorem Via.keep (v : Via h i e) : Via (h ++ [f]) i e := by
  obtain ⟨j,seen,hb⟩ := v
  exact ⟨j,seen.keep,hb.keep⟩

theorem Via.link (v : Via h i e) (reason : e.actor = f.actor ∨ Synchronizes e f) :
    HB (h ++ [f]) i h.length := by
  obtain ⟨j,seen,hb⟩ := v
  exact hb.keep.trans (seen.link reason)

theorem Trace.owner_active (trace : Trace h s) (owned : s.owner = some t) :
    s.status t = .active := by
  induction trace with
  | nil => contradiction
  | @snoc h s e s' prior next ih =>
    cases next with
    | before | after | access => exact ih owned
    | unlock => contradiction
    | @start u wait =>
      have active := ih owned
      by_cases same : u = t
      · subst u; simp
      · rwa [Control.set_other _ _ same]
    | lock active _ =>
      cases owned
      exact active
    | @join u _ free =>
      have ne : u ≠ t := fun eq => free (eq.symm ▸ owned)
      rw [Control.set_other _ _ ne]
      exact ih owned

/-- Every previous main-thread initialization precedes the start of each
worker that is now active or already joined. -/
theorem Trace.started (trace : Trace h s) (init : Occurs h i .before)
    (live : s.status t ≠ .pending) : Via h i (.start t) := by
  induction trace with
  | nil => contradiction
  | snoc prior next ih =>
    rcases init.prev with old | ⟨_,eq⟩
    · cases next with
      | before | lock | access | unlock | after => exact (ih old live).keep
      | @start u _ =>
        by_cases same : u = t
        · subst u; exact old.via (.inl rfl)
        · rw [Control.set_other _ _ same] at live
          exact (ih old live).keep
      | @join u active _ =>
        by_cases same : u = t
        · subst u; exact (ih old (by simp [active])).keep
        · rw [Control.set_other _ _ same] at live
          exact (ih old live).keep
    · subst eq
      cases next with
      | before pending => exact False.elim (live (pending t))

theorem Trace.ended (trace : Trace h s) (final : Occurs h i .after) :
    s.status t = .joined := by
  induction trace with
  | nil => contradiction
  | snoc prior next ih =>
    rcases final.prev with old | ⟨_,eq⟩
    · have ended := ih old
      cases next with
      | before | lock | access | unlock | after => exact ended
      | @start u pending =>
        by_cases same : u = t
        · subst u; simp [pending] at ended
        · rwa [Control.set_other _ _ same]
      | @join u _ _ =>
        by_cases same : u = t
        · subst u; simp
        · rwa [Control.set_other _ _ same]
    · subst eq
      cases next with
      | after all => exact all t

/-- The last two fields describe the paths out of a critical section.
If the worker no longer holds the mutex, its access has a later release.
If another worker holds it, that worker has already acquired after the
release. Neither field presupposes order of the next ordinary event. -/
structure Protected (h : List Event) (s : Control) (i : Nat) (t : Bool) : Prop where
  started : s.status t ≠ .pending
  joined : s.status t = .joined → Via h i (.join t)
  released : s.owner ≠ some t → Via h i (.unlock t)
  acquired : ∀ u, t ≠ u → s.owner = some u → Via h i (.lock u)

theorem Protected.advance (p : Protected h s i t) (seen : Occurs h i (.access t))
    (next : Next s e s') : Protected (h ++ [e]) s' i t := by
  constructor
  · cases next with
    | before | lock | unlock | access | after => exact p.started
    | @start u _ | @join u _ _ =>
      by_cases same : u = t
      · subst u; simp
      · rw [Control.set_other _ _ same]
        exact p.started
  · intro now
    cases next with
    | before | lock | unlock | access | after => exact (p.joined now).keep
    | @start u _ =>
      by_cases same : u = t
      · subst u; simp at now
      · rw [Control.set_other _ _ same] at now
        exact (p.joined now).keep
    | @join u _ _ =>
      by_cases same : u = t
      · subst u; exact seen.via (.inr (.join rfl))
      · rw [Control.set_other _ _ same] at now
        exact (p.joined now).keep
  · intro free
    cases next with
    | before | start | join | access | after => exact (p.released free).keep
    | lock _ empty => exact (p.released (by simp [empty])).keep
    | @unlock u held =>
      by_cases same : u = t
      · subst u; exact seen.via (.inl rfl)
      · exact (p.released (by simp [held,same])).keep
  · intro u ne held
    cases next with
    | before | start | join | access | after => exact (p.acquired u ne held).keep
    | unlock => contradiction
    | lock _ empty =>
      cases held
      have rel := p.released (by simp [empty])
      exact ⟨_,.last,rel.link (.inr .lock)⟩

theorem Trace.protected (trace : Trace h s) (seen : Occurs h i (.access t)) :
    Protected h s i t := by
  induction trace with
  | nil => contradiction
  | @snoc h s e s' prior next ih =>
    rcases seen.prev with old | ⟨rfl,eq⟩
    · exact (ih old).advance old next
    · subst eq
      cases next with
      | access held =>
        have active := prior.owner_active held
        refine ⟨by simp [active],by simp [active],by simp [held],?_⟩
        intro u ne owned
        exact False.elim (ne (Option.some.inj (held.symm.trans owned)))

theorem Trace.toBefore (trace : Trace h s) (pending : ∀ t, s.status t = .pending)
    (seen : Occurs h i e) (ord : e.ordinary) : HB (h ++ [.before]) i h.length := by
  cases e with
  | before => exact seen.link (.inl rfl)
  | access t => exact False.elim ((trace.protected seen).started (pending t))
  | after =>
    have joined := trace.ended (t:=false) seen
    simp [pending] at joined
  | _ => contradiction

theorem Trace.toAccess (trace : Trace h s) (owned : s.owner = some t)
    (seen : Occurs h i e) (ord : e.ordinary) : HB (h ++ [.access t]) i h.length := by
  have active := trace.owner_active owned
  cases e with
  | before =>
    have begin := trace.started (t:=t) seen (by simp [active])
    exact begin.link (.inr (.start rfl))
  | access u =>
    by_cases same : u = t
    · subst u; exact seen.link (.inl rfl)
    · exact ((trace.protected seen).acquired t same owned).link (.inl rfl)
  | after =>
    have joined := trace.ended (t:=t) seen
    simp [active] at joined
  | _ => contradiction

theorem Trace.toAfter (trace : Trace h s) (joined : ∀ t, s.status t = .joined)
    (seen : Occurs h i e) (ord : e.ordinary) : HB (h ++ [.after]) i h.length := by
  cases e with
  | before | after => exact seen.link (.inl rfl)
  | access t => exact ((trace.protected seen).joined (joined t)).link (.inl rfl)
  | _ => contradiction

theorem Trace.ordered (trace : Trace h s) : Ordered h := by
  induction trace with
  | nil => intro i j e f first; contradiction
  | @snoc h s ev final prior next ih =>
    intro i j e f first second lt x y
    have bound := second.bound
    simp only [List.length_append,List.length_cons,List.length_nil] at bound
    have past : Occurs h i e := first.prev.resolve_right (by omega)
    rcases second.prev with old | ⟨rfl,rfl⟩
    · exact (ih i j e f past old lt x y).keep
    · cases next with
      | before pending => exact prior.toBefore pending past x
      | access held => exact prior.toAccess held past x
      | after joined => exact prior.toAfter joined past x
      | _ => contradiction

theorem Trace.raceFree (trace : Trace h s) : ¬DataRace h := by
  rintro ⟨i,j,e,f,x,y,⟨ord,ord',ne⟩,left,right⟩
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · exact left (trace.ordered _ _ _ _ x y lt ord ord')
  · subst j
    exact ne (congrArg Event.actor (Option.some.inj (x.symm.trans y)))
  · exact right (trace.ordered _ _ _ _ y x gt ord' ord)

/-- Negative control on a static graph only. The two worker accesses have
neither ownership nor a synchronizing path. -/
def unguarded : List Event := [.start false,.start true,.access false,.access true]

theorem unguarded_races : DataRace unguarded := by
  refine ⟨2,3,.access false,.access true,rfl,rfl,⟨trivial,trivial,by decide⟩,?_,?_⟩
  · intro hb
    cases hb with
    | step first last _ reason =>
      simp [Occurs,unguarded] at first last
      subst first
      subst last
      rcases reason with same | sync
      · contradiction
      · cases sync
    | trans left right =>
      have a := left.lt
      have b := right.lt
      omega
  · intro hb
    have bound := hb.lt
    omega

theorem unguarded_rejected (s : Control) : ¬Trace unguarded s :=
  fun valid => valid.raceFree unguarded_races

/-- Positive control exercises both workers, ownership handoff, multiple
ordinary events and final main-thread access. -/
def protectedPair : List Event :=
  [.before,.start false,.start true,.lock false,.access false,.access false,.unlock false,
   .lock true,.access true,.unlock true,.join true,.join false,.after]

theorem protectedPair_reachable : ∃ s, Trace protectedPair s := by
  have init := Trace.nil.snoc (.before (fun _ => rfl))
  have spawned := (init.snoc (.start (t:=false) rfl)).snoc (.start (t:=true) rfl)
  have first := (spawned.snoc (.lock (t:=false) rfl rfl)).snoc (.access rfl)
  have one := (first.snoc (.access rfl)).snoc (.unlock rfl)
  have second := (one.snoc (.lock (t:=true) rfl rfl)).snoc (.access rfl)
  have two := second.snoc (.unlock rfl)
  have joined := (two.snoc (.join (t:=true) rfl (by intro eq; contradiction))).snoc
    (.join (t:=false) rfl (by intro eq; contradiction))
  have final := joined.snoc (.after (by intro t; cases t <;> rfl))
  exact ⟨_,final⟩

theorem protectedPair_safe : ¬DataRace protectedPair := by
  obtain ⟨_,run⟩ := protectedPair_reachable
  exact run.raceFree

end Theseus.Library.Concurrent.Race
