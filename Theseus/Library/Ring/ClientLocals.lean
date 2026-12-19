import Theseus.Library.Ring.ClientCleanup
import Theseus.Library.ScalarExit

/-! Scope invariants for preserving a ring and its borrow while the
caller keeps younger scalar objects. The last active destructor
forces the younger objects to retire in reverse declaration order. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Covers (n : Nat) (ids : List Nat) (m : Memory) :=
  ∀ j b, m.blocks[j]? = some (some b) →
    j ∈ ids ∨ (fresh n).owns j ∨ j = 1 ∧ Reverse.Client.Plain b

structure Scalar (j : Nat) (m : Memory) : Prop where
  away : 8 < j
  active : ∃ b, m.blocks[j]? = some (some b) ∧ ScalarExit.Simple b ∧ b.size = 1

def ownedInt (γ : GName) (j : Nat) (x : Int) :=
  iprop(owner γ j .auto .int 1 ∗ integer γ ⟨j,0⟩ 0 x)

variable {p : Program} {V : View} {A : Attachment} {n i j cost : Nat} {W : Nat → Prop}
  {m out : Memory} {ids : List Nat} {γ : GName} {x : Int}

theorem Context.cover (ctx : Context n m) : Covers n [] m :=
  fun j b h => .inr (ctx.covers j b h)

theorem Covers.after (h : Covers n ids m) (step : Changes m out cost W) :
    Covers n ids out := by
  intro j b hb
  by_cases old : j < m.blocks.size
  · have atOld : m.blocks[j]? = some m.blocks[j] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[j] with
    | none => rw [eq] at atOld; simp [step.dead j atOld] at hb
    | some c =>
      rw [eq] at atOld
      obtain ⟨cells,pres⟩ := step.shape _ _ atOld
      cases Option.some.inj (Option.some.inj (hb.symm.trans pres))
      exact h j c atOld
  · have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    simp [step.retired j (Nat.le_of_not_lt old) lt] at hb

theorem Covers.add (h : Covers n ids m) (size : out.blocks.size = m.blocks.size + 1)
    (same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Covers n (m.blocks.size :: ids) out := by
  intro j b hb
  have bound := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases old : j < m.blocks.size
  · rw [same j old] at hb
    exact (h j b hb).imp_left (List.mem_cons_of_mem _)
  exact .inl (by rw [show j = m.blocks.size by omega]; simp)

theorem Scalar.after (h : Scalar j m) (step : Changes m out cost W) : Scalar j out := by
  obtain ⟨b,hb,good,sz⟩ := h.active
  obtain ⟨cells,eq⟩ := step.shape j b hb
  exact ⟨h.away,_,eq,good,sz⟩

theorem Scalar.lt (h : Scalar j m) : j < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.active.choose_spec.1).choose

theorem Scalar.other (h : Scalar i m) (diff : i ≠ j) : Scalar i (Dynamic.released m j) := by
  obtain ⟨b,hb,good,sz⟩ := h.active
  exact ⟨h.away,b,(Dynamic.released_other _ diff).trans hb,good,sz⟩

theorem Covers.retire (h : Covers n (j :: ids) m) (s : Scalar j m) :
    Covers n ids (Dynamic.released m j) := by
  intro k b hb
  have diff : k ≠ j := by
    rintro rfl
    simp [Dynamic.released_at s.active.choose_spec.1] at hb
  rw [Dynamic.released_other _ diff] at hb
  exact (h k b hb).imp_left (fun mem => (List.mem_cons.mp mem).resolve_left diff)

theorem Covers.pending (h : Covers n [] m) (scope : ∃ names ids,
    m.scopes = [{names,owned := ids ++ [2,1],exits := [("",.loc ⟨2,0⟩)]},{}] ∧
    ∀ i ∈ ids, m.blocks[i]? = some none) : Pending n m :=
  ⟨scope,fun j b hb => (h j b hb).resolve_left (by simp)⟩

theorem keep {m out : Memory} (recover : Recover V A) (held : A.held (fresh n) m)
    (live : V.live (fresh n).site n m)
    (same : ∀ j, j ≤ 8 → out.blocks[j]? = m.blocks[j]?) (rt : out.constantFloor = none) :
    A.held (fresh n) out ∧ V.live (fresh n).site n out := by
  have held' : A.held (fresh n) out := by
    refine A.preserve held ?_
    intro j b inside hb
    change j = 2 ∨ 2+2 ≤ j ∧ j ≤ 2+6 at inside
    exact ⟨b.cells,(same j (by omega)).trans hb⟩
  have r := V.range live
  obtain ⟨b,hb,tail⟩ := r.allocated
  have r' : Range out (fresh n).base n :=
    ⟨r.nz,⟨b,(same _ (by change 1 ≤ 8; decide)).trans hb,tail⟩,rt⟩
  exact ⟨held',recover held' r' (V.capacity live).1 (V.capacity live).2⟩

theorem Scalar.keepRing (s : Scalar j m) (recover : Recover V A) (held : A.held (fresh n) m)
    (live : V.live (fresh n).site n m) :
    A.held (fresh n) (Dynamic.released m j) ∧
      V.live (fresh n).site n (Dynamic.released m j) :=
  keep recover held live (fun _ le => Dynamic.released_other _ (Nat.ne_of_lt (Nat.lt_of_le_of_lt le s.away)))
    (V.range live).runtime

theorem Scalar.release (s : Scalar j m) (rt : m.constantFloor = none) :
    heap γ m ∗ ownedInt γ j x ⊢ |==> heap γ (Dynamic.released m j) := by
  obtain ⟨b,hb,good,sz⟩ := s.active
  have nz := s.away
  have alloc : Allocation m j b .auto .int [x].length :=
    ⟨by omega,hb,good.1.1,good.2.1,sz⟩
  have release := retire_array (γ := γ) (xs := [x]) (g := 0) alloc
    (Dynamic.released_at hb) (fun _ h => Dynamic.released_other m h) rt
  unfold ownedInt
  iintro ⟨W,O,I⟩
  iapply release
  simp only [slice,List.length_cons,List.length_nil]
  iframe

theorem Scalar.leave {k : Code} {vs : Stack} (s : Scalar j m) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) := by
  obtain ⟨_,hb,good,_⟩ := s.active
  exact ScalarExit.destroy good (Nat.ne_of_gt (Nat.lt_trans (by decide) s.away)) hb

end Theseus.Library.Ring.Client
