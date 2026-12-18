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

end Theseus.Fixture
