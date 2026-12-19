import Theseus.Library.Mini.MovePair
import Theseus.Library.Mini.AssignExact

namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem owners.exchange {γ : GName} {s t : Site} {q r : State}
    {m out : Memory} {b c : Budget} {cost : Nat}
    (target : Ready m s q) (donor : Ready m t r) (plan : PlanAt m q.plan b)
    (shared : r.plan = q.plan)
    (left : Ready out s r) (right : Ready out t (State.empty r.plan))
    (budget' : PlanAt out r.plan c)
    (independent : ∀ j, r.owns s j → ¬(State.empty r.plan).owns t j)
    (change : Reclaim m out cost (writes s t q) q.dynamic) :
    heap γ m ∗ owners concrete concretePlan γ s q t r b ⊢ |==>
      (heap γ out ∗ owners concrete concretePlan γ s r t (State.empty r.plan) c) := by
  have cover := ((resources.covers target).append (resources.covers donor)).append
    (planBatch.covers plan)
  change Covers m (both s q t r ++ planBatch q.plan b) _ at cover
  have unique : ((both s r t (State.empty r.plan) ++ planBatch r.plan c).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨both.unique left right independent,planBatch.unique _ _,?_⟩
    rintro a ha b hb rfl
    exact (both.member ha).elim
      (fun hit => left.layout.external _ hit (planBatch.member hb))
      (fun hit => right.layout.external _ hit (planBatch.member hb))
  have step := heap.exchange (γ := γ) cover unique
    (fun _ _ mem => (List.mem_append.mp mem).elim (both.valid left right) (planBatch.valid budget'))
    (by
      intro k mem
      rw [List.map_append,List.mem_append] at mem
      left
      rcases mem with obj|budget
      · left
        rcases both.member obj with (site|dyn)|donor
        · exact .inl (.inl site)
        · exact .inr (.inr dyn)
        · exact .inr (donor_after donor)
      · exact .inr (shared ▸ planBatch.member budget))
    (by
      intro j lt no
      apply change.same j lt
      rintro ((obj|plan)|member)
      · exact no (.inl (.inl obj))
      · exact no (.inr plan)
      · exact no (.inl (.inr (.inl member)))) change.runtime
  unfold owners
  rw [show concretePlan.own = budget from rfl]
  unfold budget
  iintro ⟨W,P,B⟩
  ihave T := pair.tickets_iff.1 $$ P
  ihave T := (tickets.append _ _).2 $$ [$T $B]
  imod step $$ [$W $T] with ⟨W,T⟩
  imodintro
  ihave ⟨T,B⟩ := (tickets.append _ _).1 $$ T
  ihave P := pair.tickets_iff.2 $$ T
  iframe

theorem assignment {p : Program} (link : Header.Linked library p) :
    Assignment p concrete concretePlan := by
  constructor
  · intro γ m s t q r b k vs left right valid legal shared apart ordinary room i order stack hd
    refine Rule.inspect (owners.read (m := m) (s := s) (t := t) (q := q) (r := r)
      (b := b) left right valid) ?_
    rintro ⟨target,donor,plan⟩
    obtain ⟨out,run,change,a,d,budget⟩ := assign (i := i) link target donor plan
      legal shared apart hd ordinary room
    have now : PlanAt out r.plan (counted b q.items) := shared.symm ▸ budget
    have sep := apart_after (s := s) donor (fun j own hit => apart j (.inl own) (.inl hit))
    refine Rule.lift (out := out) (exit := .value (.loc s.loc)) (word := releases q.items) run ?_
    unfold assigned
    iintro ⟨W,R⟩
    imod owners.exchange target donor plan shared a d now sep change $$ [$W $R] with ⟨W,R⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,change,expired target a d shared change,
      fun _ => kept donor shared apart change,a.layout,d.layout,now.layout,sep⟩
  · intro γ m s q k vs live ordinary room i order stack hd
    rw [show concrete.own = representation from rfl]
    refine Rule.inspect (representation.read (m := m) (s := s) (q := q) (phase := .live) live) ?_
    intro h
    have same : ∀ j, Kept m (Method.padded m 1) j := fun _ lt => Object.holes_at lt 1
    have post := h.extend same h.runtime
    refine Rule.lift (out := Method.padded m 1) (exit := .value (.loc s.loc)) (word := [])
      (self (i := i) link h hd ordinary room) ?_
    unfold unchanged
    rw [show concrete.own = representation from rfl]
    iintro ⟨W,R⟩
    imod representation.exchange h post (fun _ a => .inl a) (fun j lt _ => same j lt)
      $$ [$W $R] with ⟨W,R⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,post.layout⟩

end Theseus.Library.Mini.Transfer
