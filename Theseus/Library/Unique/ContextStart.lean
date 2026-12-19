import Theseus.Library.Unique.Context

/-! Extend a caller scope by an empty, allocated, or moved owner. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed

variable {V : View} {xs : List Item} {f : Fresh} {m out : Memory}
  {n : Nat} {h : Holding} {x : Int} {d : Site}

theorem Context.before_root (c : Context V f.rest f.before xs) (a : Item) (ha : a ∈ xs)
    {j : Nat} (w : a.owns j) : j < f.bs.size :=
  a.bound (c.live a ha) w

theorem Context.declared (c : Context V f.rest f.before xs)
    (step : Created f m out n (fun _ => False))
    (pending : Pending f m) (prior : ∀ j : Nat, j < f.bs.size → m.blocks[j]? = f.bs[j]?)
    (flow : Flow f.before m []) (new : V.valid out (f.site m) h)
    (extra : ∀ j, f.bs.size ≤ j → j < m.blocks.size → (Item.mk (f.site m) h).owns j) :
    Context V f.rest out (⟨f.site m,h⟩::xs) := by
  have keep := flow.trans (step.flow pending new.1 (.empty _) (.empty _))
  refine c.created step keep new ?_ rfl (fun _ w => owns_cons.mpr (.inr w))
    (fun _ lo hi _ => owns_cons.mpr (.inl (extra _ lo hi)))
  intro a ha
  refine V.keep (a := a) (c.live _ ha) ?_
  intro j w
  have old := c.before_root a ha w
  exact (step.other j (Nat.lt_trans old pending.bound) (Nat.ne_of_lt old) id).trans (prior j old)

theorem Context.empty (c : Context V f.rest f.before xs)
    (step : Created f f.destination out 2 (fun _ => False))
    (new : V.valid out (f.site f.destination) none) :
    Context V f.rest out (⟨f.site f.destination,none⟩::xs) := by
  refine c.declared step (f.pending c.nz c.runtime) (fun _ => f.prior) f.flow new ?_
  intro j lo hi
  simp only [Fresh.destination,Array.size_push] at hi
  exact .inl (.inl (by dsimp [Fresh.site]; omega))

theorem Context.make (c : Context V f.rest f.before xs)
    (step : Created f (initialized f x) out 3 (fun _ => False))
    (new : V.valid out (f.site (initialized f x)) (initialValue f x)) :
    Context V f.rest out (⟨f.site (initialized f x),initialValue f x⟩::xs) := by
  have start := f.pending c.nz c.runtime
  have add := Dynamic.scalar_allocated x (m := f.destination) (by have := start.bound; omega)
    start.runtime
  have pending : Pending f (initialized f x) :=
    ⟨start.nz,rfl,(add.prior _ start.bound).trans start.root,add.runtime⟩
  refine c.declared step pending (fun _ lt =>
    (add.prior _ (Nat.lt_trans lt start.bound)).trans (f.prior lt))
    (f.flow.trans (allocated_flow add)) new ?_
  intro j lo hi
  simp only [initialized,Dynamic.install,Fresh.destination,Array.size_push] at hi
  by_cases eq : j = f.bs.size
  · exact .inl (.inl eq)
  exact .inr (congrArg some (by simp [Fresh.destination]; omega : f.destination.blocks.size = j))

theorem Context.move (c : Context V f.rest f.before [⟨d,h⟩])
    (step : Created f f.destination out 4 (· = d.member))
    (new : V.valid out (f.site f.destination) h) (empty : V.valid out d none) :
    Context V f.rest out [⟨f.site f.destination,h⟩,⟨d,none⟩] := by
  have pending := f.pending c.nz c.runtime
  have prior : V.valid f.destination d h := V.reserve (c.live _ (.head _))
  have change := step.flow pending new.1 (V.member prior.1) (V.member empty.1)
  refine c.created step (f.flow.trans change) new (by simpa [View.liveItems] using empty) rfl ?_ ?_
  · intro j old
    simp only [owns_cons,Item.owns] at old ⊢
    rcases old with (w|w)|w
    · exact .inr (.inl (.inl w))
    · exact .inl (.inr w)
    · exact .inr (.inr w)
  · intro j lo hi _
    simp only [Fresh.destination,Array.size_push] at hi
    exact owns_cons.mpr (.inl (.inl (.inl (by dsimp [Fresh.site]; omega))))

end Theseus.Library.Unique.Caller
