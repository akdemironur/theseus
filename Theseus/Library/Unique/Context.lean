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

end Theseus.Library.Unique.Caller
