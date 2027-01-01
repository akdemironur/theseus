import M19Execution

namespace Theseus.Library.Mini.Self
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {q : State} {x : Item}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  {xs : List Int} {b d : Int}

def budget (b d : Int) : Budget := ⟨-1,b,d⟩

theorem grow_result (h : Ready m s q) (plan : PlanAt m q.plan (budget b d))
    (valid : App.allowed xs b d) (first : q.Borrow 0 x) (le : q.size < limit)
    (guarded : m.blocks[0]? = some none) (caller : App.caller k)
    (room : m.blocks.size + 9*q.size + 28 ≤ 2^31) (vs : Stack) :
    Grow.Result App.program (growCall m s q x k vs) (setup m s q x) s q
      (Push.next q) (some x) (budget b d) (pending k) vs := by
  have old := advance h
  have f := outerFrame h x
  have sz := f.size
  rw [inner_size] at sz
  have ok := old.extend f.prior f.runtime
  have before : PlanAt (inner m s) q.plan (budget b d) :=
    plan.transport (fun _ _ lt => inner_prior lt) old.runtime
  have guard : (inner m s).blocks[0]? = some none :=
    (inner_prior (Array.getElem?_eq_some_iff.mp guarded).choose).trans guarded
  have live := before.transport (fun _ _ => f.prior _) f.runtime
  have legal : (budget b d).Legal := ⟨by change Fits (-1); unfold Fits; decide,
    valid.2.2.2.1,valid.2.2.2.2⟩
  have enough : q.size < Push.next q := (grow_bounds le).1
  refine Grow.run rfl ok live legal ((f.prior _ (Array.getElem?_eq_some_iff.mp guard).choose).trans guard)
    (.inl ⟨0,first⟩) (by omega) (grow_bounds le).2 enough rfl
    (fun _ _ => caller.1 _ _) ?_ (by omega)
  intro j
  have safe : escapesCleanup (Catch.object j) k = false :=
    Bool.eq_false_iff.mpr fun hit => caller.2 j (escapesCleanup_iff.mpr hit)
  exact safe

theorem first_value (first : q.Borrow 0 x) (values : q.contents = xs) :
    Grow.desired q (some x) = xs ++ xs.take 1 := by
  have read := first.read
  rw [values] at read
  rw [Grow.desired,values]
  cases xs with
  | nil => contradiction
  | cons a rest =>
    have eq : a = x.value := Option.some.inj read
    subst a
    rfl

theorem run (valid : App.allowed xs b d) (entry : App.entry m s q xs b d)
    (caller : App.caller k) (hd : gather order stack = ([.loc s.loc],vs)) (i : Info) :
    ∃ stop w, Segment App.program (.live (.invoke i App.symbol order :: k) stack m) stop w ∧
      App.effects m s q xs b d k vs stop w := by
  obtain ⟨h,plan⟩ := App.toReady valid entry
  obtain ⟨values,full,_,_,guarded,_,room⟩ := entry
  have len : q.size = xs.length := by rw [← values]; simp [State.contents,Mini.values,State.size]
  have pos : 0 < q.size := len.symm ▸ valid.1
  have le : q.size < limit := len.symm ▸ valid.2.1
  obtain ⟨x,first⟩ : ∃ x, q.Borrow 0 x := ⟨q.items[0],List.getElem?_eq_getElem pos⟩
  have f := outerFrame h x
  have size := inner_size m s
  have setup_size : (setup m s q x).blocks.size = m.blocks.size + 4 := by rw [f.size,size]
  have finish : Wrapper.Cleanup App.program (inner m s) (setup m s q x)
      (Push.tail (tail k)) (tail k) vs := Push.cleanup
  have hi := valid.2.2.2.2.2
  rcases grow_result h plan valid first le guarded caller room vs with
    ⟨impossible,_⟩|⟨_,success|failure⟩
  · contradiction
  · obtain ⟨v,out,paid,passed,count,contents,cap,path,step,next,charge,_⟩ := success
    obtain ⟨intact,done,current⟩ := f.success (advance h) step next
    have result := (through_push (i := i) h first hd caller.1 (by omega) full le path
      (by intro eq; cases eq)).follow ((finish.normal intact).trans (normal done.effect.scopes))
    refine ⟨_,_,result,?_⟩
    change v.size = q.size + 1 at count
    obtain ⟨alloc,copies,old⟩ := passed.balance
    change Copy.Debited (-1) v.size paid.allocations at alloc
    change Copy.Debited b v.size paid.copies at copies
    change paid.destroyed = d at old
    unfold Copy.Debited at alloc copies
    have paid_eq : paid = budget (if b < 0 then b else b - (xs.length+1 : Nat)) d := by
      cases paid
      simp only [budget,Budget.mk.injEq] at *
      split <;> exact ⟨by omega,by omega,by omega⟩
    rw [App.effects,ite_eq_right (by omega)]
    have bill := charged h (Wrapper.close_plan (advance h) charge)
    rw [counted_saturated _ _ (by omega), paid_eq] at bill
    have number : q.items.length = xs.length := len
    rw [number] at bill
    refine ⟨_,v,rfl,?_,App.fromReady (kept h current) (by omega),
      contents.trans (first_value first values),?_,done.shared,?_,
      fun j hit => ((done.expired j).mpr hit).2,App.fromPlan bill,callerFrame done.effect⟩
    · rw [Grow.completedEvents,setup_size,Site.entry,Site.loc,App.temporary]
    · rw [cap,Push.next,grow,ite_eq_right (by omega),len,Nat.min_comm]
    · intro j hit
      exact Nat.le_trans (by omega) (done.fresh j hit)
  · obtain ⟨v,out,paid,final,extra,code,lt,_,passed,refused,path,step,old,charge,_,_,located⟩ := failure
    change v.size < q.size+1 at lt
    obtain ⟨alloc,copies,prior⟩ := passed.balance
    change Copy.Debited (-1) v.size paid.allocations at alloc
    change Copy.Debited b v.size paid.copies at copies
    change paid.destroyed = d at prior
    unfold Copy.Debited at alloc copies
    cases refused with
    | allocation no => omega
    | copy _ empty =>
      obtain ⟨intact,done,current⟩ := f.rollback (advance h) step old
      have result := (through_push (i := i) h first hd caller.1 (by omega) full le path
        (by intro eq; cases eq)).follow ((finish.unwind intact).trans (unwind done.effect.scopes))
      refine ⟨_,_,result,?_⟩
      have exhausted : b = v.size := by omega
      have final_eq : paid.spend .allocation = budget 0 d := by
        rw [Budget.disabled (by change paid.allocations < 0; omega)]
        cases paid
        simp only [budget,Budget.mk.injEq] at *
        exact ⟨by omega,by omega,by omega⟩
      have bill := charged h (Wrapper.close_plan (advance h) charge)
      rw [final_eq,counted_saturated _ _ hi,show (v.items.length : Int) = b from exhausted.symm] at bill
      rw [App.effects,ite_eq_left (by omega)]
      refine ⟨_,_,rfl,?_,App.fromReady (kept h current) pos,App.fromPlan bill,
        Nat.le_trans (by omega) done.fresh,done.error,callerFrame done.effect⟩
      rw [located.rollback setup_size,exhausted,Int.toNat_natCast]

end Theseus.Library.Mini.Self
