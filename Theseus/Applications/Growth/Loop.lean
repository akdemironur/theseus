import Theseus.Applications.Growth.Iteration

/-! Apply the generic while rule to the current prefix and its remaining copy budget. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Mini.Copy

variable {p : Program} {m mid : Memory} {s t : Site} {q u v : Mini.State} {j : Nat} {b : Budget}
  {k : Code} {vs : Stack} {start nextState : Theseus.State}

theorem Run.lead (run : Run p nextState m s q t u j b k vs) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n,c,paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,progress,entry.trans tail⟩

theorem Run.cons (run : Run p nextState mid s q t v j (Append.nextBudget b) k vs)
    (f : Frame m s q t u j b) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (change : Progress m mid s q t u v j (Append.nextBudget b) 1 0) (entry : To p start nextState) :
    Run p start m s q t u j b k vs := by
  obtain ⟨out,w,n,c,paid,final⟩ := run
  refine ⟨out,w,n+1,c,.step ok available paid,?_⟩
  rcases final with ⟨size,progress,tail⟩ | ⟨lt,d,code,final,refused,progress,tail⟩
  · exact .inl ⟨size,Progress.prepend f change progress,entry.trans tail⟩
  · exact .inr ⟨lt,d,code,final,refused,Progress.prepend f change progress,entry.trans tail⟩

/-- Number of unvisited elements. The copy and allocation counters
are independent of the decreasing measure and may each force an early exit. -/
def remaining (q : Mini.State) (a : Mini.State × Budget) := q.size - a.1.size

def preserved (s : Site) (q : Mini.State) (t : Site) (j : Nat)
    (a : Mini.State × Budget) (cur : Memory) : Prop :=
  Frame cur s q t a.1 j a.2 ∧ cur.blocks.size + 7*remaining q a + 1 ≤ 2^31

theorem loop (link : Header.Linked library p) (f : Frame m s q t u j b)
    (phase : Object.Ordinary k) (safe : ∀ i, escapesCleanup (Catch.object i) k = false)
    (room : m.blocks.size + 7*(q.size-u.size)+1 ≤ 2^31) :
    Run p (.live (.exec Syntax.loop :: k) vs m) m s q t u j b k vs := by
  let post := fun (a : Mini.State × Budget) cur st => Run p st cur s q t a.1 j a.2 k vs
  refine Framework.While.prove (p:=p) (e:=Syntax.condition) (body:=Syntax.body)
    (x:=(u,b)) (k:=k) (vs:=vs) (m:=m) (preserved s q t j) (remaining q) post
    ⟨f,room⟩ (fun _ _ _ _ front suffix => Run.lead suffix front) ?guard ?iteration ?done
  case guard => exact fun _ _ inv => inv.1.test
  case iteration =>
    rintro ⟨current,paid⟩ cur ⟨now,free⟩ active resume
    have lt : current.size < q.size := Nat.sub_pos_iff_lt.mp active
    obtain ⟨x,borrow⟩ : ∃ x, q.Borrow current.size x := ⟨_,List.getElem?_eq_getElem lt⟩
    have enough : cur.blocks.size+8 ≤ 2^31 := by omega
    by_cases alloc : paid.allocations = 0
    · exact stop link now borrow (.allocation alloc) phase safe enough
    by_cases copy : paid.copies = 0
    · exact stop link now borrow (.copy alloc copy) phase safe enough
    obtain ⟨out,effect,run⟩ := step (vs:=vs) link now borrow alloc copy phase (by omega)
    refine Run.cons (resume (current.push (Append.nextItem cur x),Append.nextBudget paid) out ⟨effect.frame,?_⟩ ?_) now alloc copy effect run
    · simp only [remaining,effect.effect.size,effect.size] at free ⊢
      omega
    · simp only [remaining,effect.size]
      omega
  case done =>
    rintro ⟨current,paid⟩ cur ⟨now,_⟩ eq
    have hit : current.size = q.size := Nat.le_antisymm now.bound (Nat.sub_eq_zero_iff_le.mp eq)
    exact ⟨cur,current,0,paid,.nil _,.inl ⟨hit,now.initial,.refl⟩⟩

end Theseus.Applications.Rebuild.Scan
