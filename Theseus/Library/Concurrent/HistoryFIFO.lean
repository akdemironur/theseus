import Theseus.Library.Concurrent.HistoryLinear

/-! Laws for arbitrary positions of a legal explanation. Accepted items
are tagged by the producer's operation identifier. A successful removal
records both its own identifier and the exact item it received. -/
namespace Theseus.Library.Concurrent.History

variable {n : Nat} {start xs : List Int} {h : Log} {l pre suf : List Action} {x : Action}
  {i : Id} {v out : Int} {a : Answer}

theorem Legal.capacity (good : Legal n start l xs) (fits : start.length ≤ n) : xs.length ≤ n := by
  induction good with
  | empty => exact fits
  | @step _ _ _ _ op _ _ eq ih =>
    have bound := Fifo.capacity ih op
    rw [eq] at bound
    exact bound

theorem Legal.prefix (good : Legal n start l xs) (split : l = pre ++ suf) :
    ∃ ys, Legal n start pre ys := by
  induction good generalizing suf with
  | empty =>
    have zero : pre = [] := by simp at split; exact split.1
    exact ⟨start,zero.symm ▸ .empty⟩
  | @step l before after j op ans old eq ih =>
    cases rev : suf.reverse with
    | nil =>
      have nil : suf = [] := by simpa using rev
      rw [nil,List.append_nil] at split
      exact ⟨after,split ▸ old.step eq⟩
    | cons last tail =>
      have decomp := congrArg List.reverse rev
      rw [List.reverse_reverse,List.reverse_cons] at decomp
      rw [decomp,← List.append_assoc] at split
      have lastEq := List.append_inj_right' split rfl
      rw [lastEq] at split
      exact ih (List.append_cancel_right split)

theorem Legal.last (good : Legal n start (pre ++ [x]) xs) :
    ∃ ys, Legal n start pre ys ∧ Fifo.step n ys x.op = (x.answer,xs) := by
  generalize split : pre ++ [x] = full at good
  cases good with
  | empty => simp at split
  | step prev step =>
    have last := List.append_inj_right' split rfl
    rw [last] at split
    rw [List.append_cancel_right split,List.cons.inj last |>.1]
    exact ⟨_,prev,step⟩

/-- A contract application with the exact abstract state on each side
of any chosen invocation, independent of the execution length. -/
theorem Legal.atPoint (good : Legal n start (pre ++ x :: suf) xs) :
    ∃ before after, Legal n start pre before ∧ Legal n start (pre ++ [x]) after ∧
      Fifo.step n before x.op = (x.answer,after) := by
  obtain ⟨after,prior⟩ := good.prefix (List.append_cons pre x suf)
  obtain ⟨before,old,applied⟩ := prior.last
  exact ⟨before,after,old,prior,applied⟩

theorem Legal.push (good : Legal n start (pre ++ ⟨i,.push v,a⟩ :: suf) xs)
    (fits : start.length ≤ n) :
    ∃ before after, Legal n start pre before ∧ Legal n start (pre ++ [⟨i,.push v,a⟩]) after ∧
      ((before.length = n ∧ a = .pushed false ∧ after = before) ∨
       (before.length < n ∧ a = .pushed true ∧ after = before ++ [v])) := by
  obtain ⟨before,after,prior,next,eq⟩ := good.atPoint
  refine ⟨before,after,prior,next,?_⟩
  have bound := prior.capacity fits
  simp only [Fifo.step] at eq
  split at eq
  · cases eq
    exact .inr ⟨by assumption,rfl,rfl⟩
  · cases eq
    exact .inl ⟨by omega,rfl,rfl⟩

theorem Legal.pop (good : Legal n start (pre ++ ⟨i,.pop out,a⟩ :: suf) xs) :
    ∃ before after, Legal n start pre before ∧ Legal n start (pre ++ [⟨i,.pop out,a⟩]) after ∧
      ((before = [] ∧ a = .popped false out ∧ after = before) ∨
       ∃ x, before = x :: after ∧ a = .popped true x) := by
  obtain ⟨before,after,prior,next,eq⟩ := good.atPoint
  refine ⟨before,after,prior,next,?_⟩
  cases before with
  | nil =>
    cases eq
    exact .inl ⟨rfl,rfl,rfl⟩
  | cons x tail =>
    cases eq
    exact .inr ⟨x,rfl,rfl⟩

theorem Legal.size (good : Legal n start (pre ++ ⟨i,.size,a⟩ :: suf) xs) :
    ∃ before, Legal n start pre before ∧ Legal n start (pre ++ [⟨i,.size,a⟩]) before ∧
      a = .size before.length := by
  obtain ⟨before,after,prior,next,eq⟩ := good.atPoint
  cases eq
  exact ⟨before,prior,next,rfl⟩

structure Item where
  source : Id
  value : Int
  deriving DecidableEq, Repr

structure Delivery where
  consumer : Id
  item : Item
  deriving DecidableEq, Repr

def Action.accepted : Action → Option Item
  | ⟨id,.push v,.pushed true⟩ => some ⟨id,v⟩
  | _ => none

def Action.removed : Action → Option (Id × Int)
  | ⟨id,.pop _,.popped true v⟩ => some (id,v)
  | _ => none

def Delivery.result (d : Delivery) := (d.consumer,d.item.value)

/-- A queue with operation identities. All aliasing of equal payloads is
resolved by appending and consuming the original tagged item in order. -/
inductive Flow (n : Nat) : List Action → List Delivery → List Item → Prop
  | empty : Flow n [] [] []
  | accept {l d q i v} : Flow n l d q → q.length < n →
    Flow n (l ++ [⟨i,.push v,.pushed true⟩]) d (q ++ [⟨i,v⟩])
  | full {l d q i v} : Flow n l d q → q.length = n →
    Flow n (l ++ [⟨i,.push v,.pushed false⟩]) d q
  | remove {l d q i out item} : Flow n l d (item :: q) →
    Flow n (l ++ [⟨i,.pop out,.popped true item.value⟩]) (d ++ [⟨i,item⟩]) q
  | vacant {l d i out} : Flow n l d [] →
    Flow n (l ++ [⟨i,.pop out,.popped false out⟩]) d []
  | size {l d q i} : Flow n l d q →
    Flow n (l ++ [⟨i,.size,.size q.length⟩]) d q

theorem Legal.flow (good : Legal n [] l xs) :
    ∃ d q, Flow n l d q ∧ q.map Item.value = xs := by
  induction good with
  | empty => exact ⟨[],[],.empty,rfl⟩
  | @step l before after id op ans prev step ih =>
    obtain ⟨d,q,flow,rfl⟩ := ih
    have bound := prev.capacity (by simp)
    simp at bound
    cases op with
    | push v =>
      simp only [Fifo.step,List.length_map] at step
      split at step
      · cases step
        exact ⟨d,_,flow.accept (by assumption),by simp⟩
      · cases step
        exact ⟨d,q,flow.full (by omega),rfl⟩
    | pop out =>
      cases q with
      | nil =>
        cases step
        exact ⟨d,[],flow.vacant,rfl⟩
      | cons item tail =>
        cases step
        exact ⟨_,tail,flow.remove,rfl⟩
    | size =>
      simp only [Fifo.step,List.length_map] at step
      cases step
      exact ⟨d,q,flow.size,rfl⟩

variable {d : List Delivery} {q : List Item}

theorem Flow.fifo (flow : Flow n l d q) :
    d.map Delivery.item ++ q = l.filterMap Action.accepted := by
  induction flow with
  | empty => rfl
  | accept _ _ ih => simp [Action.accepted,← ih]
  | remove _ ih => simpa [List.filterMap_cons,Action.accepted] using ih
  | full _ _ ih | vacant _ ih | size _ ih => simpa [List.filterMap_cons,Action.accepted] using ih

theorem Flow.outputs (flow : Flow n l d q) :
    d.map Delivery.result = l.filterMap Action.removed := by
  induction flow with
  | empty => rfl
  | remove _ ih => simp [Action.removed,Delivery.result,ih]
  | accept _ _ ih | full _ _ ih | vacant _ ih | size _ ih => simpa [List.filterMap_cons,Action.removed] using ih

theorem Flow.identities (flow : Flow n l d q) :
    ((d.map Delivery.item ++ q).map Item.source).Sublist (l.map Action.id) ∧
      (d.map Delivery.consumer).Sublist (l.map Action.id) := by
  induction flow with
  | empty => exact ⟨.refl _,.refl _⟩
  | @accept l d q i v _ _ ih =>
    constructor
    · simpa [List.map_append] using ih.1.append (List.Sublist.refl [i])
    · rw [List.map_append]
      exact ih.2.trans (List.sublist_append_left _ _)
  | @remove l d q i out item _ ih =>
    constructor
    · rw [List.map_append (l₁:=l)]
      exact List.Sublist.trans (by simpa using ih.1) (List.sublist_append_left _ _)
    · simpa using ih.2.append (List.Sublist.refl [i])
  | full _ _ ih | vacant _ ih | size _ ih =>
    rw [List.map_append (f:=Action.id)]
    exact ⟨ih.1.trans (List.sublist_append_left _ _),ih.2.trans (List.sublist_append_left _ _)⟩

/-- Every accepted identity occurs exactly once, either in its unique
delivery or still in the queue. Consumer identifiers are distinct too. -/
theorem Flow.noReuse (flow : Flow n l d q) (ids : (l.map Action.id).Nodup) :
    ((d.map Delivery.item ++ q).map Item.source).Nodup ∧
      (d.map Delivery.consumer).Nodup :=
  ⟨ids.sublist flow.identities.1,ids.sublist flow.identities.2⟩

structure Conserved (n : Nat) (l : List Action) (xs : List Int)
    (d : List Delivery) (q : List Item) : Prop where
  flow : Flow n l d q
  final : q.map Item.value = xs
  bound : xs.length ≤ n
  fifo : d.map Delivery.item ++ q = l.filterMap Action.accepted
  outputs : d.map Delivery.result = l.filterMap Action.removed
  sources : ((d.map Delivery.item ++ q).map Item.source).Nodup
  consumers : (d.map Delivery.consumer).Nodup

theorem Legal.conservation (good : Legal n [] l xs) (ids : (l.map Action.id).Nodup) :
    ∃ d q, Conserved n l xs d q := by
  obtain ⟨d,q,flow,final⟩ := good.flow
  obtain ⟨sources,consumers⟩ := flow.noReuse ids
  exact ⟨d,q,flow,final,good.capacity (by simp),flow.fifo,flow.outputs,sources,consumers⟩

theorem Schedule.conservation (scheduled : Schedule n h [] xs) (valid : Protocol h) :
    ∃ l d q, Legal n [] l xs ∧ Explains h l ∧ Placed h l ∧ Conserved n l xs d q := by
  obtain ⟨l,good,placed⟩ := scheduled.placement valid
  obtain ⟨d,q,conserved⟩ := good.conservation placed.unique
  exact ⟨l,d,q,good,placed.explains valid,placed,conserved⟩

theorem Schedule.capacity (scheduled : Schedule n h start xs) (fits : start.length ≤ n) :
    xs.length ≤ n := by
  induction scheduled with
  | empty => exact fits
  | call _ ih | ret _ ih => exact ih fits
  | @commit _ _ _ _ _ op _ _ _ eq ih =>
    have bound := Fifo.capacity (ih fits) op
    rw [eq] at bound
    exact bound

end Theseus.Library.Concurrent.History
