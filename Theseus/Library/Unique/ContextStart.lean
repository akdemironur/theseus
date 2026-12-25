import Theseus.Library.Unique.Check

/-! Callers track the active declarations and coverage of all live
storage. Coverage is a property of the physical store, independent of
which permissions the caller might elect to discard. -/
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed

structure Context (V : View) (rest : List Scope) (m : Memory) (xs : List Item) : Prop where
  live : V.liveItems m xs
  scopes : m.scopes = lexical xs :: rest
  zero : m.blocks[0]? = some none
  runtime : m.constantFloor = none
  cover : ∀ (j : Nat) b, m.blocks[j]? = some (some b) → owns xs j

variable {V : View} {rest : List Scope} {m mid out : Memory} {xs ys : List Item}
  {a : Item} {j cost : Nat} {q : Point} {W : Nat → Prop} {f : Fresh}
  {x : Int} {h : Holding} {s d : Site} {b : Block}

theorem old_of_no_reuse (step : Flow m out []) (lt : j < m.blocks.size)
    (alive : out.blocks[j]? = some (some b)) : ∃ a, m.blocks[j]? = some (some a) := by
  obtain ⟨val,eq⟩ : ∃ val, m.blocks[j]? = some val := ⟨_,Array.getElem?_eq_getElem lt⟩
  cases val with
  | none => cases alive.symm.trans (step.holes _ eq)
  | some val => exact ⟨_,eq⟩

theorem Context.nz (c : Context V rest m xs) : m.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp c.zero).choose

theorem Context.before (c : Context V rest m xs) (id : String) :
    (Fresh.mk m.blocks id (lexical xs) rest).before = m := by
  simp only [Fresh.before,← c.scopes]

theorem Context.post (c : Context V rest m xs) (step : Post m out cost W q)
    (flow : Flow m out q.toList) (live : V.liveItems out ys)
    (names : lexical xs = lexical ys)
    (remain : ∀ j, owns xs j → q ≠ some j → owns ys j) :
    Context V rest out ys := by
  refine ⟨live,by rw [step.scopes,c.scopes,names],flow.holes _ c.zero,
    by simpa [Memory.constantFloor,step.scopes] using c.runtime,?_⟩
  intro j b hb
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  have ne : out.blocks[j]? ≠ some none := by simp [hb]
  have old := Nat.lt_of_not_ge (fun ge => ne (step.retired _ ge lt))
  obtain ⟨val,eq⟩ : ∃ val, m.blocks[j]? = some val := ⟨_,Array.getElem?_eq_getElem old⟩
  cases val with
  | none => exact (ne (flow.holes _ eq)).elim
  | some val => exact remain _ (c.cover _ _ eq) (fun e => ne (step.freed _ e))

theorem Context.read (c : Context V rest m xs) (step : Post m out cost (fun _ => False) none) :
    Context V rest out xs := by
  refine c.post step (step.flow trivial (.empty _) (.empty _)) ?_ rfl (fun _ a _ => a)
  intro a mem
  have valid := c.live a mem
  exact V.keep (a := a) valid (fun _ w => step.other _ (a.bound valid w) id (by simp))

theorem Context.start (V : View) (rt : (Memory.mk #[none] rest).constantFloor = none) :
    Context V rest ⟨#[none],lexical [] :: rest⟩ [] := by
  refine ⟨by simp [View.liveItems],rfl,rfl,rt,?_⟩
  rintro (_|j) b h <;> simp at h

theorem Context.created (c : Context V f.rest f.before xs)
    (step : Created f mid out cost W) (flow : Flow f.before out [])
    (new : V.valid out (f.site mid) h) (tail : V.liveItems out ys)
    (names : lexical xs = lexical ys)
    (old : ∀ j, owns xs j → owns (⟨f.site mid,h⟩::ys) j)
    (added : ∀ j, f.bs.size ≤ j → j < mid.blocks.size →
      (∃ b, out.blocks[j]? = some (some b)) → owns (⟨f.site mid,h⟩::ys) j) :
    Context V f.rest out (⟨f.site mid,h⟩::ys) := by
  have sc := (List.cons.inj c.scopes).1
  have before : ∀ a ∈ xs, a.site.root < f.bs.size :=
    fun _ mem => V.in_bounds (c.live _ mem).1 (.inl rfl)
  refine ⟨List.forall_mem_cons.mpr ⟨new,tail⟩,?_,flow.holes _ c.zero,step.runtime,?_⟩
  · have place := f.lexical sc before mid h
    have eq : lexical (⟨f.site mid,h⟩::xs) = lexical (⟨f.site mid,h⟩::ys) := by
      have names1 := congrArg Scope.names names
      have names2 := congrArg Scope.owned names
      have names3 := congrArg Scope.exits names
      simp only [lexical,List.map_cons] at *
      rw [names1,names2,names3]
    rw [step.scopes,place,eq]
  intro j b hb
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases prior : j < f.bs.size
  · obtain ⟨a,ha⟩ := old_of_no_reuse flow prior hb
    exact old j (c.cover _ a ha)
  have ne : out.blocks[j]? ≠ some none := by simp [hb]
  have hi := Nat.le_of_not_gt (fun gt => ne (step.retired _ gt lt))
  rcases Nat.eq_or_lt_of_le hi with eq|lo
  · exact owns_cons.mpr (.inl (.inl (.inr eq)))
  exact added j (Nat.le_of_not_gt prior) lo ⟨b,hb⟩

/-! Extend a caller scope by an empty, allocated, or moved owner. -/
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
