import Theseus.Framework.Automatic.Table

/-! A lexical inventory for two independent families of resources.
Each binding retains its owned slots, spatial assertion and destruction
law. The sum keeps the original interleaving, including scalar exits. -/
noncomputable section
namespace Theseus.Framework.Automatic.Table

variable {α β δ : Type}

def sum (T : Table α) (U : Table β) : Table (α ⊕ β) where
  id := Sum.elim T.id U.id
  root := Sum.elim T.root U.root
  owned := Sum.elim T.owned U.owned
  dtor := Sum.elim T.dtor U.dtor
  resource γ := Sum.elim (T.resource γ) (U.resource γ)
  valid m := Sum.elim (T.valid m) (U.valid m)
  cost := Sum.elim T.cost U.cost
  contains a := by
    cases a with
    | inl a => exact T.contains a
    | inr b => exact U.contains b
  active := by
    rintro m (a|b) h
    · exact T.active (a := a) h
    · exact U.active (a := b) h
  present := by
    rintro m (a|b) j h w
    · exact T.present (a := a) h w
    · exact U.present (a := b) h w
  keep := by
    rintro m out (a|b) h same zero rt
    · exact T.keep (a := a) h same zero rt
    · exact U.keep (a := b) h same zero rt

/-- Transport one binding and all its observations into another table.
No disjointness, name freshness or order follows from this map alone. -/
structure Inclusion (T : Table α) (S : Table β) (inj : α → β) : Prop where
  id : ∀ a, S.id (inj a) = T.id a
  root : ∀ a, S.root (inj a) = T.root a
  owned : ∀ a, S.owned (inj a) = T.owned a
  dtor : ∀ a, S.dtor (inj a) = T.dtor a
  resource : ∀ γ a, S.resource γ (inj a) = T.resource γ a
  valid : ∀ m a, S.valid m (inj a) = T.valid m a
  cost : ∀ a, S.cost (inj a) = T.cost a

variable {T : Table α} {S : Table β} {U : Table δ} {f : α → β} {g : β → δ}

theorem Inclusion.refl (T : Table α) : Inclusion T T _root_.id :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem Inclusion.trans (h : Inclusion T S f) (k : Inclusion S U g) :
    Inclusion T U (g ∘ f) :=
  ⟨fun a => (k.id _).trans (h.id a),fun a => (k.root _).trans (h.root a),
   fun a => (k.owned _).trans (h.owned a),fun a => (k.dtor _).trans (h.dtor a),
   fun γ a => (k.resource _ _).trans (h.resource γ a),
   fun m a => (k.valid _ _).trans (h.valid m a),fun a => (k.cost _).trans (h.cost a)⟩

theorem Inclusion.inl (T : Table α) (U : Table β) : Inclusion T (T.sum U) Sum.inl :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem Inclusion.inr (T : Table α) (U : Table β) : Inclusion U (T.sum U) Sum.inr :=
  ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl⟩

theorem Inclusion.step (h : Inclusion T S f) {a : α} {m out : Memory}
    (done : T.Step a m out) : S.Step (f a) m out := by
  refine ⟨done.scopes,?_,done.zero,done.runtime,?_,?_,done.retired⟩
  · rw [h.cost]; exact done.size
  · rw [h.owned]; exact done.keep
  · rw [h.owned]; exact done.expired

open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- Dispatch destruction by the actual binding. Interleaved cleanup
and the cumulative slot charge now follow from Destructor.cleanup. -/
theorem Destructor.sum {p : Program} (left : T.Destructor p) (right : S.Destructor p) :
    (T.sum S).Destructor p := by
  rintro m γ k vs (a|b) valid room
  · refine Rule.consequence (left (γ := γ) (k := k) (vs := vs) (m := m) a valid room) .rfl ?_
    intro e out ev
    iintro %facts
    ipureintro
    exact ⟨facts.1,(Inclusion.inl T S).step facts.2⟩
  · refine Rule.consequence (right (γ := γ) (k := k) (vs := vs) (m := m) b valid room) .rfl ?_
    intro e out ev
    iintro %facts
    ipureintro
    exact ⟨facts.1,(Inclusion.inr T S).step facts.2⟩

end Theseus.Framework.Automatic.Table
