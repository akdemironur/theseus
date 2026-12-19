import Theseus.Library.Unique.UseAssign

/-! Frame an arbitrary collection of other live owners around a reset.
The incoming object can be null or newly allocated by the argument.
The new identity cannot overlap any old member or pointee. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed

variable {V : View} {m mid out : Memory} {rest : List Scope} {xs ys zs : List Item}
  {s : Site} {h r : Holding} {x : Int} {j : Nat}

theorem live_perm (a : V.liveItems m xs) (pr : xs.Perm ys) : V.liveItems m ys :=
  fun b mem => a b (pr.mem_iff.mpr mem)

theorem owns_perm (a : owns xs j) (pr : xs.Perm ys) : owns ys j := by
  obtain ⟨b,mem,w⟩ := a
  exact ⟨b,pr.mem_iff.mp mem,w⟩

theorem Context.replace (c : Context V rest m xs)
    (before : xs.Perm (⟨s,h⟩ :: zs)) (after : ys.Perm (⟨s,r⟩ :: zs))
    (names : lexical xs = lexical ys)
    (away : ∀ b ∈ zs, (Item.mk s h).Away b)
    (sc : mid.scopes = m.scopes)
    (size : m.blocks.size ≤ mid.blocks.size)
    (old : ∀ j : Nat, j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
    (added : ∀ j, m.blocks.size ≤ j → j < mid.blocks.size → targetOf r = some j)
    (step : Post mid out 2 (· = s.member) (targetOf h))
    (live : V.valid out s r) : Context V rest out ys := by
  have first := live_perm c.live before
  have source : V.valid m s h := first _ (.head _)
  have start := Flow.append size old
  have active := V.frame source.1 (out := mid) (fun _ w => old _ (V.in_bounds source.1 w))
  have target : Target mid (targetOf h) := source.2.transport (fun _ _ lt => old _ lt)
  have flow := start.trans (step.flow target (V.member active) (V.member live.1))
  have keep : V.liveItems out zs := by
    intro b mem
    have ok := first b (.tail _ mem)
    refine V.keep (a := b) ok ?_
    intro j w
    have ne := fun other => Item.disjoint (a := ⟨s,h⟩) (b := b) source ok (away b mem) other w
    have lt := b.bound ok w
    exact (step.other j (Nat.lt_of_lt_of_le lt size) (fun eq => ne (.inl (.inr eq)))
      (fun eq => ne (.inr eq))).trans (old j lt)
  refine ⟨live_perm (List.forall_mem_cons.mpr ⟨live,keep⟩) after.symm,
    by rw [step.scopes,sc,c.scopes,names],flow.holes _ c.zero,
    by simpa [Memory.constantFloor,step.scopes,sc] using c.runtime,?_⟩
  intro j b hb
  apply owns_perm _ after.symm
  rw [owns_cons]
  have ne : out.blocks[j]? ≠ some none := by simp [hb]
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  have prior := Nat.lt_of_not_ge (fun ge => ne (step.retired j ge lt))
  by_cases orig : j < m.blocks.size
  · obtain ⟨val,eq⟩ : ∃ val, m.blocks[j]? = some val := ⟨_,Array.getElem?_eq_getElem orig⟩
    cases val with
    | none => exact (ne (flow.holes j eq)).elim
    | some val =>
      have was := owns_cons.mp (owns_perm (c.cover _ _ eq) before)
      rcases was with (w|w)|w
      · exact .inl (.inl w)
      · exact (ne (step.freed j w)).elim
      · exact .inr w
  · exact .inl (.inr (added j (Nat.le_of_not_gt orig) prior))

end Theseus.Library.Unique.Caller
