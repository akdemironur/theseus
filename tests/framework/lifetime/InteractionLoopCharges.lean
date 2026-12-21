import InteractionLoop

/-! Common strengthening of either traversal at the exact pre-unwind cursor.
    Keep the old vector's representation in the caller frame. Only the
    temporary vector, its shared plan and the index are exchanged. -/
noncomputable section
namespace GrowthReplay.InteractionLoop
open Theseus Library Library.Mini Mini.Grow Logic Logic.Indexed Iris Iris.BI
open Applications.Rebuild
local bi (IProp CppGF)

variable {p : Program} {m out : Memory} {s t : Site} {q u v : Mini.State}
    {j n d : Nat} {b c final : Budget} {k : Code} {vs : Stack} {xs : List Item}
    {code : Int} {start : Theseus.State} {γ : GName}

/-- The fold agrees with every admissible payment history. -/
theorem fullFee (paid : Copy.Passed b n c) (len : xs.length = n) :
    fee xs b = 7*n := by
  induction paid generalizing xs with
  | nil => cases xs <;> first | rfl | cases len
  | step alloc copy _ ih =>
    cases xs with
    | nil => cases len
    | cons x xs =>
      rw [advance alloc copy,ih (Nat.succ.inj len)]
      omega

theorem shortFee (paid : Copy.Passed b n c) (stop : Copy.Refused c d code final)
    (lt : n < xs.length) : fee xs b = 7*n+d+1 := by
  induction paid generalizing xs with
  | nil =>
    cases xs with
    | nil => cases lt
    | cons x xs =>
      cases stop with
      | allocation alloc => simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc]
      | copy alloc copy => simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc,copy]
  | step alloc copy _ ih =>
    cases xs with
    | nil => cases lt
    | cons x xs =>
      rw [advance alloc copy,ih stop (Nat.lt_of_succ_lt_succ lt)]
      omega

def cursor (j n : Nat) : Batch :=
  [(ownerKey j,.owner .auto .int 1),(cellKey ⟨j,0⟩,.cell 0 .int .live (.num n))]

def batch (t : Site) (u : Mini.State) (j : Nat) (b : Budget) : Batch :=
  (resources t u ++ planBatch u.plan b) ++ cursor j u.size

theorem member {a : Key} (h : a ∈ (batch t u j b).map Prod.fst) :
    Scan.writes t u j a.1 := by
  simp only [batch,List.map_append,List.mem_append] at h
  rcases h with old | idx
  · exact .inl (old.imp resources.member planBatch.member)
  simp only [cursor,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at idx
  rcases idx with rfl | rfl <;> exact .inr rfl

theorem fresh (f : Scan.Frame m s q t u j b) :
    ((batch t u j b).map Prod.fst).Nodup := by
  simp only [batch,List.map_append,List.nodup_append]
  refine ⟨⟨resources.unique f.tmp.layout,planBatch.unique _ _,?_⟩,
    by simp [cursor,ownerKey,cellKey],?_⟩
  · rintro a ha e he rfl
    exact f.tmp.layout.external _ (resources.member ha) (planBatch.member he)
  rintro a ha e he rfl
  have hit : u.touches t a.1 := (List.mem_append.mp ha).imp resources.member planBatch.member
  simp only [cursor,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> exact f.outside.2 hit

theorem covers (f : Scan.Frame m s q t u j b) :
    Covers m (batch t u j b) (Scan.writes t u j) := by
  have atPlan : PlanAt m u.plan b := by rw [f.shared]; exact f.plan
  refine ((resources.covers f.tmp).append (planBatch.covers atPlan)).append ?_
  intro a e ok eq
  rcases ok.single eq.symm f.slot.present rfl with rfl | rfl <;> simp [cursor]

theorem valid (f : Scan.Frame m s q t u j b) {a : Key} {e : Entry}
    (h : (a,e) ∈ batch t u j b) : Valid m a e := by
  simp only [batch,List.mem_append] at h
  rcases h with (tmp|plan)|idx
  · exact resources.valid f.tmp tmp
  · exact planBatch.valid (by rw [f.shared]; exact f.plan) plan
  simp only [cursor,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at idx
  rcases idx with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b:=Scan.index u.size) ⟨f.slot.nz,f.slot.present,rfl,rfl,rfl⟩
  · exact .element f.slot

/-- Progress determines the source of each output key. A scalar table
    cell and its storage are distinct keys, as are distinct table slots. -/
theorem exchange (f : Scan.Frame m s q t u j b) (step : Scan.Progress m out s q t u v j c n d) :
    heap γ m ∗ tickets γ (batch t u j b) ⊢ |==>
      (heap γ out ∗ tickets γ (batch t v j c)) := by
  refine heap.exchange (covers f) (fresh step.frame) (fun _ _ => valid step.frame) ?_
    step.effect.same step.frame.original.runtime
  intro a h
  rcases member h with ((site|⟨pos,eq⟩|item)|plan)|idx
  · exact .inl (.inl (.inl (.inl site)))
  · exact .inl (.inl (.inl (.inr (.inl ⟨step.cap ▸ pos,step.table ▸ eq⟩))))
  · exact (step.fresh _ item).imp_left fun old => .inl (.inl (.inr (.inr old)))
  · rw [step.frame.shared,← f.shared] at plan
    exact .inl (.inl (.inr plan))
  · exact .inl (.inr idx)

/-- At a refusal the exact exception has already been installed. The
    temporary, index and shared plan remain available for real cleanup. -/
theorem checked (f : Scan.Frame m s q t u j b) (run : Scan.Run p start m s q t u j b k vs) :
    let cost := fee (q.items.drop u.size) b
    ∃ out v n c, Copy.Passed b n c ∧
      ((v.size = q.size ∧ Scan.Progress m out s q t u v j c n 0 ∧
        To p start (.live k vs out) ∧ out.blocks.size = m.blocks.size + cost ∧
        ∀ γ (F : Assertion), heap γ m ∗ tickets γ (batch t u j b) ∗ F ⊢ |==>
          (heap γ out ∗ tickets γ (batch t v j c) ∗ F)) ∨
       (v.size < q.size ∧ ∃ d code final, Copy.Refused c d code final ∧
        Scan.Progress m out s q t u v j final n d ∧
        let raised := Dynamic.install out (Dynamic.Rollback.errorBlock code)
        To p start (.live (.propagate (Catch.object out.blocks.size) :: Scan.again :: k) vs raised) ∧
        raised.blocks.size = m.blocks.size + cost ∧
        ∀ γ (F : Assertion), heap γ m ∗ tickets γ (batch t u j b) ∗ F ⊢ |==>
          (heap γ raised ∗ tickets γ (batch t v j final) ∗ Catch.rights γ out.blocks.size code ∗ F))) := by
  intro cost
  obtain ⟨out,v,n,c,paid,done⟩ := run
  refine ⟨out,v,n,c,paid,?_⟩
  rcases done with ⟨size,effect,path⟩|⟨short,d,code,final,stop,effect,path⟩
  · refine .inl ⟨size,effect,path,?_,?_⟩
    · have len : (q.items.drop u.size).length = n := by
        rw [List.length_drop,← show q.size = q.items.length from rfl,← size,effect.size]
        omega
      simp only [cost,fullFee paid len,effect.effect.size,Nat.add_zero]
    intro γ F
    iintro ⟨W,A,F⟩
    imod exchange f effect $$ [$W $A] with ⟨W,B⟩
    imodintro
    iframe
  · refine .inr ⟨short,d,code,final,stop,effect,path,?_,?_⟩
    · have lt : n < (q.items.drop u.size).length := by
        rw [List.length_drop,← show q.size = q.items.length from rfl]
        rw [effect.size] at short
        omega
      simp only [cost,shortFee paid stop lt,Dynamic.install,Array.size_push,effect.effect.size]
      omega
    intro γ F
    have nz : out.blocks.size ≠ 0 := by
      have := (Array.getElem?_eq_some_iff.mp effect.frame.slot.present).choose
      omega
    iintro ⟨W,A,F⟩
    imod exchange f effect $$ [$W $A] with ⟨W,B⟩
    imod Catch.issue (x:=code) nz effect.frame.tmp.runtime $$ W with ⟨W,E⟩
    imodintro
    iframe

theorem noUnpaid (x : Item) (xs : List Item) (b : Budget) : 3 ≤ fee (x::xs) b := by
  by_cases alloc : b.allocations = 0
  · simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc]
  by_cases copy : b.copies = 0
  · simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc,copy]
  rw [advance alloc copy]
  omega

#print axioms fullFee
#print axioms shortFee
#print axioms member
#print axioms fresh
#print axioms covers
#print axioms valid
#print axioms exchange
#print axioms checked
#print axioms noUnpaid

end GrowthReplay.InteractionLoop
