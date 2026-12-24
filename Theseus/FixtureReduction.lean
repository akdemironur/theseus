import Theseus.CoreGround

/-! Control sharing during kernel reduction on the imported C++ programs.
Case-split the outer constructors before checking each successor. This
keeps references to the same scopes and blocks syntactically alike enough
for reuse by the kernel. The checker itself is unchanged. -/

namespace Theseus.Fixture
open CoreLife

private def withMemory (m : Memory) (f : Memory → Bool) : Bool :=
  match m with
  | ⟨⟨blocks⟩, []⟩ => f ⟨⟨blocks⟩, []⟩
  | ⟨⟨blocks⟩, s :: ss⟩ => f ⟨⟨blocks⟩, s :: ss⟩

private def withState (s : State) (f : State → Bool) : Bool :=
  match s with
  | .live k vs m => withMemory m fun n => f (.live k vs n)
  | .final o => f (.final o)

private def withBook (b : Ledger.Book) (f : Ledger.Book → Bool) : Bool :=
  match b with
  | ⟨roots, ms, pend, ent⟩ => f ⟨roots, ms, pend, ent⟩

private theorem withState_eq (s : State) (f : State → Bool) : withState s f = f s := by
  cases s with
  | final => rfl
  | live k vs m =>
    obtain ⟨⟨_⟩, sc⟩ := m
    cases sc <;> rfl

private theorem withBook_eq (b : Ledger.Book) (f : Ledger.Book → Bool) : withBook b f = f b := by
  cases b
  rfl

def reduce (p : Program) : Nat → Point → Bool
  | 0, _ => false
  | n+1, ⟨s, b⟩ => withState s fun s => withBook b fun b =>
    let x : Point := ⟨s, b⟩
    x.ok checks && (outgoing p s).all fun t =>
      withState t fun t => (x.next checks t).any (reduce p n)

theorem reduce_eq_ground (p : Program) (n : Nat) : reduce p n = ground p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    cases x
    simp only [reduce, ground, rule, withState_eq, withBook_eq, ih]

theorem reduce_sound {p : Program} {n : Nat} {x : Point}
    (h : reduce p n x = true) : Closed checks p x :=
  ground_sound (n := n) (by rwa [reduce_eq_ground] at h)

/-- Check one successor at the first fork of the requested width. All
    earlier and later forks still check their full lists of successors. -/
def reduceArm (p : Program) {k : Nat} (i : Fin (k+1)) : Nat → Point → Bool
  | 0, _ => false
  | n+1, ⟨s, b⟩ => withState s fun s => withBook b fun b =>
    let x : Point := ⟨s, b⟩
    let ts := outgoing p s
    x.ok checks &&
      if ts.length == k+1 then
        ts[i.val]?.any fun t => withState t fun t => (x.next checks t).any (reduce p n)
      else
        ts.all fun t => withState t fun t => (x.next checks t).any (reduceArm p i n)

/-- Reassemble a full reduction from independently kernel-checked arms. -/
theorem reduce_of_arms {p : Program} {n k : Nat} {x : Point}
    (h : ∀ i : Fin (k+1), reduceArm p i n x = true) : reduce p n x = true := by
  induction n generalizing x with
  | zero => exact h 0
  | succ n ih =>
    obtain ⟨s, b⟩ := x
    simp only [reduceArm, reduce, withState_eq, withBook_eq, Bool.and_eq_true] at h ⊢
    refine ⟨(h 0).1, List.all_eq_true.mpr ?_⟩
    intro t mem
    by_cases size : (outgoing p s).length = k+1
    · obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp mem
      have hit := List.getElem?_eq_some_iff.mpr ⟨lt,eq⟩
      simpa only [size, beq_self_eq_true, ite_true, hit, Option.any_some] using
        (h ⟨j, size ▸ lt⟩).2
    · have valid (i : Fin (k+1)) := List.all_eq_true.mp
        (show (outgoing p s).all _ = true from by simpa [size] using (h i).2) t mem
      cases next : (Point.mk s b).next checks t with
      | none => have v := valid 0; rw [next] at v; contradiction
      | some y =>
        apply ih
        intro i
        simpa only [next, Option.any_some] using valid i

end Theseus.Fixture
