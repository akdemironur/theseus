import Theseus.Library.Unique.Automatic
import Theseus.Library.Unique.Contract

/-! An automatic declaration first reserves the root in the caller's
scope. Carry its permission through the argument and finish construction
in the resulting store. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def reservation (γ : GName) (f : Fresh) := owner γ f.bs.size .auto ty 1

def created (V : View) (γ : GName) (f : Fresh) (m : Memory) (cost : Nat) (h : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .fall ∧ ev = [] ∧ Created f m out cost (fun _ => False) ∧
    V.valid out (f.site m) h⌝ ∗ V.own γ (f.site m) h)

def Empty (p : Program) (V : View) : Prop :=
  ∀ γ (f : Fresh) m (i : Info) k vs, Pending f m → i.ty = ty → m.blocks.size + 2 ≤ 2^31 →
    Rule γ p (.live (f.emptyTail i k) vs m) m (reservation γ f) k vs (created V γ f m 2 none)

def Adopt (p : Program) (V : View) : Prop :=
  ∀ γ (f : Fresh) m (i : Info) h k vs, Pending f m → i.ty = ty → Target m (targetOf h) →
    m.blocks.size + 3 ≤ 2^31 →
    Rule γ p (.live (f.tail i adoptName k) (ptr (targetOf h) :: vs) m) m
      iprop(reservation γ f ∗ asset γ h) k vs (created V γ f m 3 h)

def Move (p : Program) (V : View) : Prop :=
  ∀ γ (f : Fresh) m (d : Site) (i : Info) h k vs, Pending f m → i.ty = ty → V.valid m d h →
    d.member < f.bs.size → Object.Ordinary k → m.blocks.size + 4 ≤ 2^31 →
    Rule γ p (.live (f.tail i moveName k) (.loc d.loc :: vs) m) m
      iprop(reservation γ f ∗ V.own γ d h) k vs
      (fun e out ev => iprop(⌜e = .fall ∧ ev = [] ∧ Created f m out 4 (· = d.member) ∧
        V.valid out (f.site m) h ∧ V.valid out d none⌝ ∗ V.own γ (f.site m) h ∗ V.own γ d none))

variable {γ : GName} {f : Fresh}

def reserveKeys (f : Fresh) : Batch := [(ownerKey f.bs.size,.owner .auto ty 1)]

theorem Fresh.issue (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    heap γ f.before ⊢ |==> (heap γ f.destination ∗ reservation γ f) := by
  have pending := f.pending nz rt
  have change : heap γ f.before ⊢ |==> (heap γ f.destination ∗ tickets γ (reserveKeys f)) := by
    refine Batch.issue (by simp [reserveKeys]) ?_ ?_ ?_
    · intro k e mem
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      exact .allocation (b := f.reserved) ⟨nz,pending.root,rfl,rfl,rfl⟩
    · intro k e ok mem
      obtain ⟨b,hb⟩ := ok.present
      have lt : k.1 < f.bs.size := (Array.getElem?_eq_some_iff.mp hb).choose
      simp [reserveKeys] at mem
      subst k
      exact Nat.lt_irrefl _ lt
    · intro k e ok
      obtain ⟨b,hb⟩ := ok.present
      exact ok.transport (f.prior (Array.getElem?_eq_some_iff.mp hb).choose) pending.runtime
  simp only [reserveKeys,tickets,reservation,owner] at change ⊢
  iintro W
  imod change $$ W with ⟨W,O,-⟩
  imodintro
  iframe

end Theseus.Library.Unique
