import Theseus.Applications.Growth.Allocate
import Theseus.Framework.SeparateLoop

/-!
The imported loop copies a suffix into fresh storage. It can propagate
before reaching the next test. The fixed-extent, falling-body model does
not apply. Reuse its numeric fold, with a stop for a refusing *attempt*.
The guard still runs and chooses the body whenever the suffix is nonempty.
-/
namespace GrowthReplay.InteractionLoop
open Theseus Library Library.Mini Mini.Grow Logic Logic.Indexed
open Applications.Rebuild Framework.JointLoop

/-- Preserve exactly the entry and both exits used by Rebuild.attempt.
    No application-specific rollback path is an input to this comparison. -/
def CopyPrefix (p : Program) : Prop :=
  ∀ {m : Memory} {s : Mini.Site} {q : Mini.State} {b : Budget} {n : Nat} {last : Addr}
    {i : Info} {order : List Nat} {stack vs : Stack} {k : Code},
    Ready m s q → PlanAt m q.plan b → b.Legal → b.allocations ≠ 0 →
    0 < n → n ≤ limit → q.size ≤ n →
    gather order stack = ([.ptr s.loc,.num n,.ptr last],vs) →
    Object.Ordinary k → (∀ j, escapesCleanup (Catch.object j) k = false) →
    m.blocks.size+7*q.size+14 ≤ 2^31 →
    let g := temp m s q n last
    Scan.Run p (.live (.invoke i growName order :: k) stack m) (prepared g b) s q g.f.site
      g.state (g.f.bs.size+9) (b.spend .allocation) (tail k) vs

variable {p : Program} {m out : Memory} {s t : Mini.Site} {q u v : Mini.State}
    {j : Nat} {b : Budget} {k : Code} {vs : Stack} {x : Item} {xs : List Item}

theorem explicit (link : Header.Linked library p) : CopyPrefix p := by
  intro m s q b n last i order stack vs k
  exact copy_prefix link

/-- The public one-attempt tariff includes the new exception block on
    failure. Neither decision nor fold can inspect the output memory. -/
def attemptFee (b : Budget) (_ : Item) (_ : List Item) : Decision Budget :=
  if b.allocations = 0 then .stop 3
  else if b.copies = 0 then .stop 8
  else .advance 0 7 (Append.nextBudget b)

def fee := Framework.SeparateLoop.budget (fun _ => 0) attemptFee

theorem advance (alloc : b.allocations ≠ 0) (copy : b.copies ≠ 0) :
    fee (x::xs) b = 7 + fee xs (Append.nextBudget b) := by
  simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc,copy]

theorem reserve (xs : List Item) (b : Budget) : fee xs b ≤ 7*xs.length+1 := by
  induction xs generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons]
    by_cases alloc : b.allocations = 0
    · simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc]; omega
    by_cases copy : b.copies = 0
    · simp [fee,Framework.SeparateLoop.budget,attemptFee,alloc,copy]; omega
    rw [advance alloc copy]
    have := ih (Append.nextBudget b)
    omega

/-- Align payment, identity and ownership at the next guard. This uses
    the same physical Progress as the operation's rollback boundary. -/
theorem resume (now : q.items.drop u.size = x :: xs)
    (alloc : b.allocations ≠ 0) (copy : b.copies ≠ 0)
    (effect : Scan.Progress m out s q t u v j (Append.nextBudget b) 1 0) :
    q.items.drop v.size = xs ∧
    out.blocks.size + fee xs (Append.nextBudget b) = m.blocks.size + fee (x::xs) b ∧
    Scan.Frame out s q t v j (Append.nextBudget b) := by
  refine ⟨?_,?_,effect.frame⟩
  · rw [effect.size,← List.drop_drop,now]
    rfl
  rw [effect.effect.size,advance alloc copy]
  omega

/-- Structural recursion uses the actual unvisited identities. The frame
    records the old vector, new allocations, plan, index and live receiver.
    A failed attempt exits on the true propagation cursor with no increment. -/
theorem traverse (link : Header.Linked library p)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (f : Scan.Frame m s q t u j b) (suffix : q.items.drop u.size = xs)
    (room : m.blocks.size + fee xs b ≤ 2^31) :
    Scan.Run p (.live (Scan.test ++ k) vs m) m s q t u j b k vs := by
  induction xs generalizing m u b with
  | nil =>
    have hit : u.size = q.size := Nat.le_antisymm f.bound (List.drop_eq_nil_iff.mp suffix)
    have guard := f.test (p:=p)
    rw [hit,Nat.sub_self] at guard
    exact ⟨m,u,0,b,.nil _,.inl ⟨hit,f.initial,
      (guard _ _).trans (To.choose (b:=false) rfl)⟩⟩
  | cons x xs ih =>
    have borrow : q.Borrow u.size x := by
      have atHead : (q.items.drop u.size)[0]? = some x := by rw [suffix]; rfl
      simpa [Mini.State.Borrow,List.getElem?_drop] using atHead
    have guard := f.test (p:=p)
    rw [decide_eq_true (Nat.sub_pos_iff_lt.mpr borrow.within)] at guard
    have start : To p (.live (Scan.test ++ k) vs m)
        (.live (.exec Syntax.body :: Scan.again :: k) vs m) :=
      (guard _ _).trans (To.choose (b:=true) rfl)
    refine Scan.Run.lead ?_ start
    by_cases alloc : b.allocations = 0
    · have src := (f.entry borrow).1
      have low : m.enter.blocks.size + 3 ≤ 2^31 := by
        change m.blocks.size + 3 ≤ 2^31
        simpa [fee,Framework.SeparateLoop.budget,attemptFee,alloc] using room
      refine Scan.refusal f borrow (.allocation alloc) ?_
      exact Append.denied (order:=[0,1]) (stack:=.loc x.loc :: .ptr t.loc :: vs)
        link f.tmp.enter f.entered src rfl (fun _ _ => phase _ _) alloc low (safe _)
    by_cases copy : b.copies = 0
    · refine Scan.stop link f borrow (.copy alloc copy) phase safe ?_
      simpa [fee,Framework.SeparateLoop.budget,attemptFee,alloc,copy] using room
    have enough : m.blocks.size + 7 ≤ 2^31 := by rw [advance alloc copy] at room; omega
    obtain ⟨mid,effect,run⟩ := Scan.step (vs:=vs) link f borrow alloc copy phase enough
    obtain ⟨tail,paid,after⟩ := resume suffix alloc copy effect
    exact Scan.Run.cons (ih after tail (paid ▸ room)) f alloc copy effect run

theorem inferredLoop (link : Header.Linked library p) (f : Scan.Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Scan.Run p (.live (.exec Syntax.loop :: k) vs m) m s q t u j b k vs := by
  have slots := reserve (q.items.drop u.size) b
  rw [List.length_drop] at slots
  change fee (q.items.drop u.size) b ≤ 7*(q.size-u.size)+1 at slots
  refine (traverse (vs:=vs) link phase safe f rfl (by omega)).lead ?_
  exact Segment.one rfl rfl

theorem inferred (link : Header.Linked library p) : CopyPrefix p := by
  intro m s q b n last i order stack vs k old credits legal ok pos le space hd ordinary safe room g
  have hp : PlanAt g.f.before g.r b := temp_plan credits
  have sz : g.f.bs.size = m.blocks.size+3 := temp_size
  have free : (prepared g b).blocks.size + 7*(q.size-g.state.size)+1 ≤ 2^31 := by
    rw [prepare_size hp]; omega
  have scan := inferredLoop (vs:=vs) (k:=tail k) link (seed old credits legal pos le space last)
    (fun _ _ => ordinary _ _) safe free
  exact scan.lead ((enter link old hd ordinary (by omega)).trans
    (prepare (k:=loopCode k) link old credits (by omega) legal ok le (fun _ _ => ordinary _ _)))

#print axioms explicit
#print axioms advance
#print axioms reserve
#print axioms resume
#print axioms traverse
#print axioms inferredLoop
#print axioms inferred

end GrowthReplay.InteractionLoop
