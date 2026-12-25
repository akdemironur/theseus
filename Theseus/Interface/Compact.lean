import Std

/-! A compactness lemma for *shared* binary decisions at countably many
observation keys. A conflict may inspect several keys, including keys that
depend on earlier answers. No finiteness of the set of conflicts is assumed. -/
namespace Theseus.Interface.Shared

abbrev Policy := Nat → Bool
def Agrees (p q : Policy) (n : Nat) := ∀ i, i < n → p i = q i
variable {C : Type}
def Loses (bad : C → Policy → Prop) (p : Policy) := ∃ c, bad c p
def LocalFailure (bad : C → Policy → Prop) :=
  ∀ p, Loses bad p → ∃ c n, ∀ q, Agrees p q n → bad c q
def Covers (bad : C → Policy → Prop) (cs : List C) :=
  ∀ p, ∃ c ∈ cs, bad c p

-- A prefix can evade any finite collection of proposed conflicts.
private def OpenAt (bad : C → Policy → Prop) (n : Nat) (p : Policy) :=
  ∀ cs : List C, ∃ q, Agrees p q n ∧ ∀ c ∈ cs, ¬ bad c q

private theorem extend (bad : C → Policy → Prop) (n : Nat) (p : Policy)
    (h : OpenAt bad n p) :
    ∃ q, Agrees p q n ∧ OpenAt bad (n+1) q := by
  classical
  let u (b : Bool) : Policy := fun i => if i = n then b else p i
  have initial (b) : Agrees p (u b) n := by
    intro i hi
    simp [u, Nat.ne_of_lt hi]
  by_cases f : OpenAt bad (n+1) (u false)
  · exact ⟨_,initial false,f⟩
  by_cases t : OpenAt bad (n+1) (u true)
  · exact ⟨_,initial true,t⟩
  unfold OpenAt at f t
  obtain ⟨xs,hx⟩ := Classical.not_forall.mp f
  obtain ⟨ys,hy⟩ := Classical.not_forall.mp t
  obtain ⟨q,agree,avoids⟩ := h (xs ++ ys)
  have next : Agrees (u (q n)) q (n+1) := by
    intro i hi
    by_cases e : i = n
    · simp [u,e]
    · simp only [u, ite_eq_right e]
      exact agree i (by omega)
  cases b : q n <;> rw [b] at next
  · exact False.elim (hx ⟨q,next,fun c hc => avoids c (List.mem_append.mpr (.inl hc))⟩)
  · exact False.elim (hy ⟨q,next,fun c hc => avoids c (List.mem_append.mpr (.inr hc))⟩)

theorem finiteCover (bad : C → Policy → Prop) (loc : LocalFailure bad) :
    (∀ p, Loses bad p) ↔ ∃ cs, Covers bad cs := by
  classical
  constructor
  · intro doomed
    apply Classical.byContradiction
    intro no
    have base : OpenAt bad 0 (fun _ => false) := by
      intro cs
      obtain ⟨q,h⟩ := Classical.not_forall.mp
        (show ¬ Covers bad cs from fun hc => no ⟨cs,hc⟩)
      exact ⟨q,fun i hi => False.elim ((Nat.not_lt_zero i) hi),fun c hc hbad => h ⟨c,hc,hbad⟩⟩
    let grow (n : Nat) (p : {q // OpenAt bad n q}) :=
      extend bad n p.val p.property
    let ps (n : Nat) : {q // OpenAt bad n q} :=
      Nat.rec (motive := fun j => {q // OpenAt bad j q}) ⟨_,base⟩
       (fun j p => ⟨Classical.choose (grow j p), (Classical.choose_spec (grow j p)).2⟩) n
    have chain (n) : Agrees (ps n).val (ps (n+1)).val n :=
      (Classical.choose_spec (grow n (ps n))).1
    let p : Policy := fun i => (ps (i+1)).val i
    have stable (i n : Nat) (le : i + 1 ≤ n) : p i = (ps n).val i := by
      induction le with
      | refl => rfl
      | @step k l ih => exact ih.trans (chain k i l)
    obtain ⟨c,n,hc⟩ := loc p (doomed p)
    obtain ⟨q,eq,miss⟩ := (ps n).property [c]
    exact miss c (by simp) (hc q fun i hi => (stable i n hi).trans (eq i hi))
  · rintro ⟨_,hits⟩ p
    obtain ⟨c,_,h⟩ := hits p
    exact ⟨c,h⟩

-- Either a particular stop decision is forbidden, or the strategy never stops.
def stopBad : Option Nat → Policy → Prop
  | some i, p => p i = true
  | none, p => ∀ i, p i = false

theorem nonlocal : (∀ p, Loses stopBad p) ∧ ¬ ∃ cs, Covers stopBad cs := by
  constructor
  · intro p
    by_cases h : ∀ i, p i = false
    · exact ⟨none,h⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp h
    exact ⟨some i, by unfold stopBad; cases eq : p i <;> simp_all⟩
  · rintro ⟨cs,h⟩
    have bound (xs : List (Option Nat)) : ∃ n, ∀ i, some i ∈ xs → i < n := by
      induction xs with
      | nil => exact ⟨0,by simp⟩
      | cons x xs ih =>
        obtain ⟨n,hx⟩ := ih
        refine ⟨n + x.getD 0 + 1,fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with eq | mem
        · subst x
          simp only [Option.getD_some]
          omega
        · have := hx i mem
          omega
    obtain ⟨n,lt⟩ := bound cs
    obtain ⟨c,mem,bad⟩ := h (fun i => decide (i = n))
    cases c with
    | none => simpa using (show decide (n = n) = false from bad n)
    | some i =>
      have ne := Nat.ne_of_lt (lt i mem)
      simp [stopBad,ne] at bad
end Theseus.Interface.Shared
