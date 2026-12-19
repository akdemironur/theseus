import Theseus.Library.Concurrent.HistoryFIFO

/-! Small contract-level controls. Positive examples use overlapping
equal arguments and both kinds of pending operation. The FIFO negative
control rules out every possible serialization of an observable history. -/
namespace Theseus.Library.Concurrent.History.Examples

def left : Id := ⟨0,0⟩
def right : Id := ⟨1,0⟩
def reader : Id := ⟨0,1⟩

def pending : Log :=
  [] ++ [.call left (.push 3)] ++ [.call right (.push 3)] ++ [.commit right (.pushed true)]

theorem pending_protocol : Protocol pending :=
  .commit (o:=.push 3) (.call (.call .empty rfl) rfl) rfl

theorem pending_schedule : Schedule 1 pending [] [3] :=
  .commit (o:=.push 3) (.call (.call .empty)) rfl rfl

theorem pending_placement :
    ∃ l, Legal 1 [] l [3] ∧ Placed pending l ∧
      Action.mk right (.push 3) (.pushed true) ∈ l ∧
      ∀ a, Action.mk left (.push 3) a ∉ l := by
  obtain ⟨l,good,placed⟩ := pending_schedule.placement pending_protocol
  have sent : Event.call right (.push 3) ∈ pending := by decide
  have outstanding : ∀ a, Event.ret right a ∉ pending := by simp [pending]
  rcases placed.pending pending_protocol sent outstanding with ⟨bad,_⟩ | ⟨a,eq,mem⟩
  · simp [project,pending,Event.id,left,right] at bad
  have response : a = .pushed true := by
    simp [project,pending,Event.id,left,right] at eq
    exact eq.symm
  subst a
  refine ⟨l,good,placed,mem,?_⟩
  intro ans found
  have hit := (placed.hit left ans).mpr ⟨_,found⟩
  simp [pending,left,right] at hit

def overlap : Log :=
  pending ++ [.ret right (.pushed true)] ++ [.commit left (.pushed false)] ++
    [.ret left (.pushed false)] ++ [.call reader (.pop 123)] ++
    [.commit reader (.popped true 3)] ++ [.ret reader (.popped true 3)]

theorem overlap_protocol : Protocol overlap := by
  have finish := Protocol.ret (o:=.push 3) (i:=right) (a:=.pushed true) pending_protocol rfl
  have full := Protocol.commit (i:=left) (a:=.pushed false) (o:=.push 3) finish rfl
  have done := Protocol.ret (o:=.push 3) (i:=left) (a:=.pushed false) full rfl
  have wait := Protocol.call (i:=reader) (o:=.pop 123) done rfl
  exact .ret (o:=.pop 123) (.commit (o:=.pop 123) wait rfl) rfl

theorem overlap_schedule : Schedule 1 overlap [] [] := by
  have success := Schedule.ret (i:=right) (a:=.pushed true) pending_schedule
  have full := Schedule.commit (i:=left) (o:=.push 3) (a:=.pushed false) (ys:=[3]) success rfl rfl
  have done := Schedule.ret (i:=left) (a:=.pushed false) full
  have wait := Schedule.call (i:=reader) (o:=.pop 123) done
  exact .ret (.commit (o:=.pop 123) wait rfl rfl)

theorem overlap_visible : Linearizes 1 (visible overlap) [] [] :=
  visible_iff.mpr (overlap_schedule.linearizes overlap_protocol)

theorem overlap_delivered :
    ∃ l d q, Legal 1 [] l [] ∧ Conserved 1 l [] d q ∧
      d.map Delivery.item = [⟨right,3⟩] := by
  obtain ⟨l,d,q,good,_,placed,flow⟩ := overlap_schedule.conservation overlap_protocol
  have order : l.map Action.point =
      [(right,.pushed true),(left,.pushed false),(reader,.popped true 3)] := by
    rw [placed.positions]
    rfl
  have gone : q = [] := List.map_eq_nil_iff.mp flow.final
  subst q
  refine ⟨l,d,[],good,flow,?_⟩
  have sent := placed.issued
  match l with
  | a :: b :: c :: [] =>
    have issued := sent a (by simp)
    cases a; cases b; cases c
    simp [Action.point] at order
    simp [overlap,pending,order,left,right,reader] at issued
    have eq := flow.fifo
    simpa [Action.accepted,order,issued] using eq
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at order

private theorem orderedTriple {l : List Action} {a b c : Action}
    (ids : (l.map Action.id).Nodup) (ab : Before l a b) (bc : Before l b c) :
    [a,b,c].Sublist l := by
  induction l with
  | nil => have := ab.right; contradiction
  | cons x tail ih =>
    simp only [List.map_cons,List.nodup_cons] at ids
    have inTail : b ∈ tail := by
      rcases List.sublist_cons_iff.mp ab with old | ⟨s,h,rest⟩
      · exact Before.right old
      · cases h
        exact List.singleton_sublist.mp rest
    have ne : b ≠ x := fun eq => ids.1 (eq ▸ List.mem_map_of_mem inTail)
    have later : Before tail b c := by
      rcases List.sublist_cons_iff.mp bc with old | ⟨s,h,_⟩
      · exact old
      · exact False.elim (ne (List.cons.inj h).1)
    rcases List.sublist_cons_iff.mp ab with old | ⟨s,h,_⟩
    · exact (ih ids.2 old later).cons x
    · cases h
      exact List.Sublist.cons_cons a later

/-- Two accepted pushes finish in order. The first pop reports the newer
item. This judgment contains no commit markers or prescribed serial order. -/
def reversed : Log :=
  [.call left (.push 3), .ret left (.pushed true),
   .call right (.push 5), .ret right (.pushed true),
   .call reader (.pop 123), .ret reader (.popped true 5)]

theorem wrong_fifo (final : List Int) : ¬ Linearizes 2 reversed [] final := by
  rintro ⟨l,legal,observed⟩
  obtain ⟨a,ma⟩ := observed.returned left (.pushed true) (by decide)
  obtain ⟨b,mb⟩ := observed.returned right (.pushed true) (by decide)
  obtain ⟨c,mc⟩ := observed.returned reader (.popped true 5) (by decide)
  have ca := observed.issued _ ma
  have cb := observed.issued _ mb
  have cc := observed.issued _ mc
  simp [reversed,left,right,reader] at ca cb cc
  subst a; subst b; subst c
  have ab := observed.realTime _ ma _ mb (by unfold Before; decide)
  have bc := observed.realTime _ mb _ mc (by unfold Before; decide)
  have order := orderedTriple observed.unique ab bc
  have bound : l.map Action.id ⊆ [left,right,reader] := by
    intro i hi
    obtain ⟨action,mem,rfl⟩ := List.mem_map.mp hi
    have inv := observed.issued _ mem
    simp [reversed] at inv
    rcases inv with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> simp [h]
  have size := observed.unique.length_le_of_subset bound
  have lower := order.length_le
  simp only [List.length_map,List.length_cons,List.length_nil] at size lower
  have eq := order.eq_of_length (by simp; omega)
  subst l
  obtain ⟨before,prior,answer⟩ := Legal.last (pre:=[⟨left,.push 3,.pushed true⟩,
    ⟨right,.push 5,.pushed true⟩]) (x:=⟨reader,.pop 123,.popped true 5⟩) legal
  obtain ⟨middle,first,built⟩ := Legal.last (pre:=[⟨left,.push 3,.pushed true⟩])
    (x:=⟨right,.push 5,.pushed true⟩) prior
  obtain ⟨initial,none,sent⟩ := Legal.last (pre:=[]) (x:=⟨left,.push 3,.pushed true⟩) first
  have nil : initial = [] := by
    generalize zero : ([] : List Action) = prefixList at none
    cases none with
    | empty => rfl
    | step => simp at zero
  subst initial
  cases sent
  cases built
  simp [Fifo.step] at answer

end Theseus.Library.Concurrent.History.Examples
