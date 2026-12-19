import Theseus.Framework.Automatic.Deferred
import Theseus.Applications.Mixed.Owner

/-! Check the shape of the actual cleanup sequence. The uninvoked
scalar exits are accounted for by the last memory transition. -/
noncomputable section
namespace Theseus.Tests.Deferred
open Framework.Automatic Logic Logic.Indexed Library Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {p : Program} {V : Unique.View}

def Restored (T : Table α) (p : Program) (xs : List α) (cost : Nat) :=
  ∀ {m : Memory} {rest : List Scope} {γ : GName} {k : Code} {vs : Stack},
    (∀ a ∈ xs, T.valid m a) → m.scopes = T.scope xs :: rest →
    (Memory.mk m.blocks rest).constantFloor = none → m.blocks.size + cost ≤ 2^31 →
    T.separate xs →
    Rule γ p (.live (.leave :: k) vs m) m (T.bundle γ xs) k vs
      (fun e out _ => iprop(⌜e = .fall ∧ Remaining T.book xs rest m out cost⌝))

/-- With only scalars there are no explicit destruction instructions. -/
example {T : Table α} (destroy : T.Destructor p) (a b : Scalar.Item) :
    Restored (T.sum Scalar.table) p [.inr a,.inr b] 0 :=
  Scalar.cleanupTail (ys := []) (zs := [a,b]) destroy rfl

example {T : Table α} (a : Scalar.Item) :
    ¬ (T.sum Scalar.table).ordered [.inr a] := by
  intro h
  cases h

private theorem same (i j : Nat) :
    (Value.loc ⟨i,0⟩ == Value.loc ⟨j,0⟩) = ((i == j) && ((0 : Nat) == 0)) := rfl

def mixed (V : Unique.View) := (Applications.Mixed.Owner.table V).sum Scalar.table

/-- A trailing scalar must survive up to and including the owner destructor. -/
example (destroy : Unique.Destroy p V) (u : Unique.Item) (a : Scalar.Item) :
    Restored (mixed V) p [.inl u,.inr a] 1 := by
  refine Scalar.cleanupLast (ys := [.inl u]) (a := a) (Applications.Mixed.Owner.discharge destroy) ?_
  change Memory.interleaveExits [u.site.root,a.root] [(Unique.dtorName,.loc ⟨u.site.root,0⟩)] =
    [(Unique.dtorName,.loc ⟨u.site.root,0⟩)]
  simp [Memory.interleaveExits,same]

/-- After a newer scalar, the owner still has to run. Older scalars
may be deferred together without adding an explicit instruction. -/
example (destroy : Unique.Destroy p V) (u : Unique.Item) (a b c : Scalar.Item)
    (distinct : u.site.root ≠ c.root) :
    Restored (mixed V) p [.inr c,.inl u,.inr a,.inr b] 1 := by
  refine Scalar.cleanupTail (ys := [.inr c,.inl u]) (zs := [a,b])
    (Applications.Mixed.Owner.discharge destroy) ?_
  change Memory.interleaveExits [c.root,u.site.root,a.root,b.root] [(Unique.dtorName,.loc ⟨u.site.root,0⟩)] =
    [("",.loc ⟨c.root,0⟩),(Unique.dtorName,.loc ⟨u.site.root,0⟩)]
  simp [Memory.interleaveExits,same,distinct]

example (V : Unique.View) (u : Unique.Item) (a : Scalar.Item) :
    ¬ (mixed V).ordered [.inl u,.inr a] := by
  change Memory.interleaveExits [u.site.root,a.root] [(Unique.dtorName,.loc ⟨u.site.root,0⟩)] ≠
    [(Unique.dtorName,.loc ⟨u.site.root,0⟩),("",.loc ⟨a.root,0⟩)]
  simp [Memory.interleaveExits,same]

end Theseus.Tests.Deferred
