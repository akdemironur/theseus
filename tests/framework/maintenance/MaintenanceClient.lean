import Theseus.Library.Method
import Theseus.Logic.Changes

/-! A public client of any indexed getter. Two observations use the same
    receiver. The first result is dropped and the second returned. -/
noncomputable section
namespace Maintenance
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Iris Iris.BI
local bi (IProp CppGF)

def Reads (p : Program) (name : String) (a : Addr) (v : Value)
    (P : GName → Assertion) (stable : Memory → Prop) : Prop :=
  ∀ m, stable m → ∀ γ i k vs, Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.invoke i name [0] :: k) (.ptr a :: vs) m) m (P γ) k vs
      (fun e out word => iprop(⌜e = .value v ∧ word = [] ∧ out = Method.padded m 1 ∧
        stable out ∧ Changes m out 1 (fun _ => False)⌝ ∗ P γ))

def Twice (p : Program) (name : String) (a : Addr) (v : Value)
    (P : GName → Assertion) (stable : Memory → Prop) : Prop :=
  ∀ m, stable m → ∀ γ i j k vs, Object.Ordinary k → m.blocks.size + 2 ≤ 2^31 →
    Rule γ p (.live (.invoke i name [0] :: .drop :: .invoke j name [0] :: k)
      (.ptr a :: .ptr a :: vs) m) m (P γ) k vs
      (fun e out word => iprop(⌜e = .value v ∧ word = [] ∧ out = Method.padded m 2 ∧
        stable out ∧ Changes m out 2 (fun _ => False)⌝ ∗ P γ))

theorem twice {p name a v P stable} (read : Reads p name a v P stable) :
    Twice p name a v P stable := by
  intro m live γ i j k vs ordinary room hist post frame next
  let tail : Code := .invoke j name [0] :: k
  apply read m live γ i (.drop :: tail) (.ptr a :: vs) ordinary (by omega) hist post frame
  intro e mid word
  iintro ⟨W,⟨%first,X⟩,F⟩
  obtain ⟨rfl,rfl,rfl,again,h⟩ := first
  simp only [List.append_nil,resume]
  have drop : To p (.live (.drop :: tail) (v :: .ptr a :: vs) (Method.padded m 1))
      (.live tail (.ptr a :: vs) (Method.padded m 1)) := Segment.one rfl rfl
  have space : (Method.padded m 1).blocks.size + 1 ≤ 2^31 := by rw [h.size]; exact room
  iapply drop.wp (read _ again γ j k vs ordinary space hist post frame (fun e out word => by
    iintro ⟨W,⟨%second,X⟩,F⟩
    obtain ⟨rfl,rfl,rfl,live',h'⟩ := second
    iapply next (.value v) (Method.padded (Method.padded m 1) 1) []
    dsimp only
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,live',h.trans h'⟩)) $$ [$W $X $F]
end Maintenance
end
