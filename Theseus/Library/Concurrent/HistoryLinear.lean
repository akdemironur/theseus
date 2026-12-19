import Theseus.Library.Concurrent.HistoryIntervals

/-! Sequential explanations are phrased only in terms of invocations,
responses and the phase-one FIFO contract. The instrumentation supplies
a witness by selecting exactly the operations with a commit point. -/
namespace Theseus.Library.Concurrent.History

structure Action where
  id : Id
  op : Op
  answer : Answer
  deriving DecidableEq

/-- A legal sequential transcript records every response, including failures. -/
inductive Legal (n : Nat) (start : List Int) : List Action → List Int → Prop
  | empty : Legal n start [] start
  | step {l xs ys i o a} :
    Legal n start l xs → Fifo.step n xs o = (a,ys) →
    Legal n start (l ++ [⟨i,o,a⟩]) ys

/-- The observer sees only calls and returns. A pending call can be omitted
or assigned a response. Obligations refer to operations by identifier,
even when the arguments or returned values coincide. -/
structure Explains (h : Log) (l : List Action) : Prop where
  unique : (l.map Action.id).Nodup
  issued : ∀ x ∈ l, Event.call x.id x.op ∈ h
  returned : ∀ i a, Event.ret i a ∈ h → ∃ op, Action.mk i op a ∈ l
  realTime : ∀ x ∈ l, ∀ y ∈ l, Before h (.ret x.id x.answer) (.call y.id y.op) → Before l x y
  thread : ∀ x ∈ l, ∀ y ∈ l, x.id.tid = y.id.tid →
    Before h (.call x.id x.op) (.call y.id y.op) → Before l x y

def Linearizes (n : Nat) (h : Log) (start final : List Int) : Prop :=
  ∃ l, Legal n start l final ∧ Explains h l

def mark : Event → Option (Id × Answer)
  | .commit i a => some (i,a)
  | _ => none

def Action.point (x : Action) := (x.id,x.answer)

/-- Stronger internal witness. Its sequence of identifiers and answers
is exactly the chronological projection of commit points. -/
structure Placed (h : Log) (l : List Action) : Prop where
  unique : (l.map Action.id).Nodup
  issued : ∀ x ∈ l, Event.call x.id x.op ∈ h
  positions : l.map Action.point = h.filterMap mark
  respects : ∀ x ∈ l, ∀ y ∈ l, ∀ a, Before h (.ret x.id a) (.call y.id y.op) → Before l x y

variable {h : Log} {l : List Action} {i : Id} {o : Op} {a : Answer}
  {n : Nat} {start xs : List Int}

theorem Placed.hit (placed : Placed h l) (i : Id) (a : Answer) :
    Event.commit i a ∈ h ↔ ∃ op, Action.mk i op a ∈ l := by
  have eq := congrArg (fun t => (i,a) ∈ t) placed.positions
  simp only [List.mem_map,List.mem_filterMap] at eq
  constructor
  · intro hit
    obtain ⟨⟨j,op,b⟩,mem,same⟩ := eq.mpr ⟨.commit i a,hit,rfl⟩
    cases same
    exact ⟨op,mem⟩
  · rintro ⟨op,mem⟩
    obtain ⟨e,seen,same⟩ := eq.mp ⟨⟨i,op,a⟩,mem,rfl⟩
    cases e <;> simp [mark] at same
    rcases same with ⟨rfl,rfl⟩
    exact seen

theorem Placed.explains (placed : Placed h l) (valid : Protocol h) : Explains h l := by
  refine ⟨placed.unique,placed.issued,?_,?_,?_⟩
  · intro i a ret
    obtain ⟨op,eq⟩ := valid.completed ret
    apply (placed.hit i a).mp
    apply (project_mem (e:=.commit i a) (i:=i) rfl).mp
    simp [eq]
  · intro x hx y hy
    exact placed.respects x hx y hy x.answer
  · intro x hx y hy same order
    obtain ⟨_,ans,edge⟩ := valid.thread same order
    exact placed.respects x hx y hy ans edge

theorem Placed.empty : Placed [] [] := by
  constructor <;> simp

theorem Placed.call (prior : Placed h l) (valid : Protocol h)
    (ready : cursor h i.tid = .idle i.seq) : Placed (h ++ [.call i o]) l := by
  refine ⟨prior.unique,fun x hx => List.mem_append_left _ (prior.issued x hx),?_,?_⟩
  · simp [prior.positions,mark]
  · intro x hx y hy ans edge
    rcases before_end.mp edge with old | ⟨same,_⟩
    · exact prior.respects x hx y hy ans old
    · have mem : Event.call y.id y.op ∈ project h i :=
        (project_mem (by rw [same]; rfl)).mpr (prior.issued y hy)
      simp [valid.idle ready] at mem

theorem Placed.ret (prior : Placed h l) : Placed (h ++ [.ret i a]) l := by
  refine ⟨prior.unique,fun x hx => List.mem_append_left _ (prior.issued x hx),?_,?_⟩
  · simp [prior.positions,mark]
  · intro x hx y hy ans edge
    rcases before_end.mp edge with old | ⟨same,_⟩
    · exact prior.respects x hx y hy ans old
    · contradiction

theorem Placed.commit (prior : Placed h l) (valid : Protocol h)
    (called : cursor h i.tid = .called i.seq o) :
    Placed (h ++ [.commit i a]) (l ++ [⟨i,o,a⟩]) := by
  have state := valid.called called
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨prior.unique,by simp,?_⟩
    intro id mem id' last eq
    obtain ⟨⟨j,op,b⟩,inList,rfl⟩ := List.mem_map.mp mem
    simp at last
    rw [last] at eq
    change j = i at eq
    subst j
    have old := (prior.hit i b).mpr ⟨op,inList⟩
    have hit : Event.commit i b ∈ project h i := (project_mem rfl).mpr old
    simp [state] at hit
  · intro x hx
    apply List.mem_append_left
    rcases List.mem_append.mp hx with old | last
    · exact prior.issued x old
    · obtain rfl := List.mem_singleton.mp last
      apply (project_mem (i:=i) rfl).mp
      simp [state]
  · simp [prior.positions,mark,Action.point]
  · intro x hx y hy ans edge
    rcases before_end.mp edge with old | ⟨same,_⟩
    · rcases List.mem_append.mp hx with first | last
      · rcases List.mem_append.mp hy with second | last
        · exact before_end.mpr (.inl (prior.respects x first y second ans old))
        · exact before_end.mpr (.inr ⟨List.mem_singleton.mp last,first⟩)
      · obtain rfl := List.mem_singleton.mp last
        have mem : Event.ret i ans ∈ project h i := (project_mem rfl).mpr old.left
        simp [state] at mem
    · contradiction

theorem Protocol.prefix {e : Event} (valid : Protocol (h ++ [e])) : Protocol h := by
  generalize eq : h ++ [e] = full at valid
  cases valid with
  | empty => simp at eq
  | call prev _ | commit prev _ | ret prev _ =>
    have last := List.append_inj_right' eq rfl
    rw [last] at eq
    rw [List.append_cancel_right eq]
    exact prev

/-- Arbitrary prefixes. Discard calls with no point yet and supply the
committed response for every operation whose return is still pending. -/
theorem Schedule.placement (scheduled : Schedule n h start xs) (valid : Protocol h) :
    ∃ l, Legal n start l xs ∧ Placed h l := by
  induction scheduled with
  | empty => exact ⟨[],.empty,.empty⟩
  | @call h start xs i o _ ih =>
    obtain ⟨l,legal,placed⟩ := ih valid.prefix
    refine ⟨l,legal,placed.call valid.prefix ?_⟩
    generalize eq : h ++ [Event.call i o] = full at valid
    cases valid with
    | empty => simp at eq
    | call _ ready =>
      have last := List.append_inj_right' eq rfl
      rw [last] at eq
      rw [List.append_cancel_right eq]
      simp at last
      rw [last.1]
      exact ready
    | commit | ret =>
      have last := List.append_inj_right' eq rfl
      simp at last
  | @commit h start xs ys i op ans _ called step ih =>
    obtain ⟨l,legal,placed⟩ := ih valid.prefix
    exact ⟨l ++ [⟨i,op,ans⟩],legal.step step,placed.commit valid.prefix called⟩
  | ret _ ih =>
    obtain ⟨l,legal,placed⟩ := ih valid.prefix
    exact ⟨l,legal,placed.ret⟩

theorem Schedule.linearizes (scheduled : Schedule n h start xs) (valid : Protocol h) :
    Linearizes n h start xs := by
  obtain ⟨l,legal,placed⟩ := scheduled.placement valid
  exact ⟨l,legal,placed.explains valid⟩

theorem Placed.pending (placed : Placed h l) (valid : Protocol h) (seen : Event.call i o ∈ h)
    (waiting : ∀ ans, Event.ret i ans ∉ h) :
    (project h i = [.call i o] ∧ ∀ ans, Action.mk i o ans ∉ l) ∨
    ∃ ans, project h i = [.call i o,.commit i ans] ∧ Action.mk i o ans ∈ l := by
  have s := valid.shape i
  replace seen : Event.call i o ∈ project h i := (project_mem rfl).mpr seen
  unfold Shape at s
  split at s
  · obtain ⟨op,ans,eq⟩ := s
    apply False.elim (waiting ans ?_)
    apply (project_mem (i:=i) rfl).mp
    simp [eq]
  · split at s
    · simp [s] at seen
    · split at s
      · simp [s] at seen
      · simp [s] at seen
        subst o
        refine .inl ⟨s,?_⟩
        intro ans step
        have hit := (placed.hit i ans).mpr ⟨_,step⟩
        have mem : Event.commit i ans ∈ project h i := (project_mem rfl).mpr hit
        simp [s] at mem
      · rename_i k op ans _
        simp [s] at seen
        subst o
        have commit : Event.commit i ans ∈ h := by
          apply (project_mem (i:=i) rfl).mp
          simp [s]
        obtain ⟨other,mem⟩ := (placed.hit i ans).mp commit
        have eq : other = op := valid.unique (placed.issued _ mem) (by
          apply (project_mem (i:=i) rfl).mp
          simp [s])
        subst other
        exact .inr ⟨ans,s,mem⟩

def visible (h : Log) := h.filter (fun e => (mark e).isNone)

private theorem before_visible {e f : Event} (h : Log) (first : mark e = none)
    (last : mark f = none) : Before (visible h) e f ↔ Before h e f := by
  constructor
  · intro s
    exact List.Sublist.trans s List.filter_sublist
  · intro s
    have sub := List.Sublist.filter (fun ev => (mark ev).isNone) s
    simpa [first,last,Before,visible] using sub

/-- Changing only the hidden commit markers does not change the abstract
linearizability test, including for histories with overlapping operations. -/
theorem visible_iff : Linearizes n (visible h) start xs ↔ Linearizes n h start xs := by
  have issued (i : Id) (o : Op) : Event.call i o ∈ visible h ↔ Event.call i o ∈ h := by
    simp [visible,mark]
  have returned (i : Id) (a : Answer) : Event.ret i a ∈ visible h ↔ Event.ret i a ∈ h := by
    simp [visible,mark]
  have order (i : Id) (a : Answer) (j : Id) (o : Op) :
      Before (visible h) (.ret i a) (.call j o) ↔ Before h (.ret i a) (.call j o) :=
    before_visible h rfl rfl
  have thread (i : Id) (op : Op) (j : Id) (o : Op) :
      Before (visible h) (.call i op) (.call j o) ↔ Before h (.call i op) (.call j o) :=
    before_visible h rfl rfl
  unfold Linearizes
  constructor
  · rintro ⟨l,legal,g⟩
    exact ⟨l,legal,g.unique,fun x hx => (issued _ _).mp (g.issued x hx),
      fun i a r => g.returned i a ((returned _ _).mpr r),
      fun x hx y hy edge => g.realTime x hx y hy ((order _ _ _ _).mpr edge),
      fun x hx y hy eq edge => g.thread x hx y hy eq ((thread _ _ _ _).mpr edge)⟩
  · rintro ⟨l,legal,g⟩
    exact ⟨l,legal,g.unique,fun x hx => (issued _ _).mpr (g.issued x hx),
      fun i a r => g.returned i a ((returned _ _).mp r),
      fun x hx y hy edge => g.realTime x hx y hy ((order _ _ _ _).mp edge),
      fun x hx y hy eq edge => g.thread x hx y hy eq ((thread _ _ _ _).mp edge)⟩

end Theseus.Library.Concurrent.History
