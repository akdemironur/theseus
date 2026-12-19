import Theseus.Library.Unique.Scope

/-! Iterated destructor rule. It accounts for all the private receiver
slots and records the exact entry word for a stack of arbitrary length. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Cleared (xs : List Item) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + xs.length
  flow : Flow m out (disposeList xs)
  expired : ∀ j, owns xs j → out.blocks[j]? = some none
  other : ∀ j, j < m.blocks.size → ¬owns xs j → out.blocks[j]? = m.blocks[j]?
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none

variable {m mid out : Memory} {a : Item} {xs : List Item} {j : Nat}
  {V : View} {γ : GName} {p : Program} {k : Code} {vs : Stack}

theorem Cleared.nil (m : Memory) : Cleared [] m m :=
  ⟨rfl,rfl,Flow.refl _,by simp [owns],fun _ _ _ => rfl,fun _ h g => (Nat.not_lt_of_ge h g).elim⟩

theorem Cleared.cons (live : V.valid m a.site a.held)
    (head : Destroyed a.site (targetOf a.held) m mid) (tail : Cleared xs mid out) :
    Cleared (a::xs) m out := by
  have flow := (head.flow live.2 (V.private_blocks live.1)).trans tail.flow
  have all : (targetOf a.held).toList ++ disposeList xs = disposeList (a :: xs) := by
    simp only [disposeList,List.filterMap_cons]
    cases targetOf a.held <;> rfl
  rw [all] at flow
  refine ⟨tail.scopes.trans head.scopes,by rw [tail.size,head.size,List.length_cons]; omega,flow,
    ?_,?_,?_⟩
  · intro j own
    exact owns_cons.mp own |>.elim
      (fun w => tail.flow.holes j (head.expired j w)) (tail.expired _)
  · intro j lt no
    rw [owns_cons,not_or] at no
    exact (tail.other j (by rw [head.size]; omega) no.2).trans (head.other j lt no.1)
  · intro j lo hi
    by_cases eq : j = m.blocks.size
    · subst j
      exact tail.flow.holes _ head.retired
    · exact tail.retired j (by rw [head.size]; omega) hi

theorem Cleared.once (h : Cleared xs m out) (target : Target m (some j)) (own : owns xs j) :
    (disposeList xs).count j = 1 :=
  h.flow.exactly_once target (fun t => t.absent (h.expired j own))

theorem Cleared.survivor {b : Block} (h : Cleared xs m out)
    (alive : out.blocks[j]? = some (some b)) : m.blocks[j]? = some (some b) ∧ ¬ owns xs j := by
  have lt := (Array.getElem?_eq_some_iff.mp alive).choose
  have ne : out.blocks[j]? ≠ some none := by simp [alive]
  have old := Nat.lt_of_not_ge (fun ge => ne (h.retired _ ge lt))
  have outside : ¬owns xs j := fun w => ne (h.expired j w)
  exact ⟨(h.other j old outside).symm.trans alive,outside⟩

theorem Cleared.empty (h : Cleared xs m out)
    (cover : ∀ (j : Nat) b, m.blocks[j]? = some (some b) → owns xs j) :
    ∀ (j : Nat) b, out.blocks[j]? ≠ some (some b) := by
  intro j b alive
  obtain ⟨prior,other⟩ := h.survivor alive
  exact other (cover _ _ prior)

theorem Destroy.all (spec : Destroy p V) (live : V.liveItems m xs)
    (room : m.blocks.size + xs.length ≤ 2^31) :
    Rule γ p (.live (teardown xs ++ k) vs m) m (V.items γ xs) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = entries xs ∧ Cleared xs m out⌝)) := by
  induction xs generalizing m with
  | nil =>
    refine Rule.lift (out := m) (exit := .fall) (word := []) Segment.refl ?_
    iintro ⟨W,-⟩
    imodintro
    iframe W
    ipureintro
    exact ⟨rfl,rfl,Cleared.nil m⟩
  | cons a xs ih =>
    have inspect : heap γ m ∗ V.items γ (a :: xs) ⊢ ⌜∀ b ∈ xs, a.Away b⌝ := by
      iintro ⟨-,A⟩
      iapply V.away_all $$ A
    apply Rule.inspect inspect
    intro away hist post frame next
    have valid := live a (.head _)
    rw [List.length_cons] at room
    have first := spec γ m a.site a.held (teardown xs ++ k) vs valid (by omega)
    rw [View.items]
    refine first.frame (V.items γ xs) hist post frame ?_
    intro e mid ev
    iintro ⟨W,⟨%facts,T⟩,F⟩
    obtain ⟨rfl,rfl,head⟩ := facts
    have tail := ih (V.remaining live away head) (by rw [head.size]; omega)
    simp only [resume]
    iapply tail (hist ++ entry a.site) post frame (fun e out ev => by
      iintro ⟨W,%result,F⟩
      obtain ⟨rfl,rfl,rest⟩ := result
      rw [List.append_assoc]
      iapply next .fall out (entry a.site ++ entries xs)
      iframe W F
      ipureintro
      exact ⟨rfl,rfl,Cleared.cons valid head rest⟩) $$ [$W $T $F]

end Theseus.Library.Unique
