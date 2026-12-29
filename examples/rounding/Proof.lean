import Spec
import Theseus.Framework.IntegralShift
import Theseus.Framework.UnaryCall
import Theseus.Logic.SegmentSound

namespace Rounding
open Theseus Theseus.Logic Theseus.Logic.Source Theseus.Framework

/-- The divisor is odd, so the closest integer is unique. -/
theorem nearest_iff (x q : Nat) :
    q = nearest x ↔ 255 * q ≤ x + 127 ∧ x ≤ 255 * q + 127 := by
  unfold nearest
  omega

private def domain (x : Int) := 0 ≤ x ∧ x < 65536
private def answer (f : Nat → Nat) (x : Int) := Value.num (f x.toNat)

private theorem shr8 {p : Program} {Γ : Context} {i j : Info} {l : Expr} {x : Int}
    (ty : i.ty = .int) (lit : literal j 8 = .num 8)
    (read : Reads p Γ l x) (fits : Fits x) :
    Reads p Γ (.binary i ">>" l (.lit j 8)) (x / 256) :=
  Reads.shr .i32 ty read (Reads.lit lit) fits (by decide) (by decide)

private theorem originalBody : Unary.Contract program original domain (answer approx255) 1 := by
  refine Unary.implement (id := "d0") (ret := .int) (nt := false) rfl rfl (by decide) ?_
  intro x fits hx cur a lookup load
  unfold domain at hx
  have val : answer approx255 x = .num ((x + x / 256 + 128) / 256) := by
    unfold answer approx255
    congr 1
    omega
  rw [val]
  refine shr8 (Γ := single "d0" x) rfl rfl ?_ ?_ cur ?_
  · refine Reads.add rfl ⟨rfl,rfl,rfl⟩ ?_ (Reads.lit rfl) ?_
    · refine Reads.add rfl ⟨rfl,rfl,rfl⟩ Reads.param (shr8 rfl rfl Reads.param fits) ?_
      unfold Fits; omega
    · unfold Fits; omega
  · unfold Fits; omega
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨a,lookup,load⟩

private theorem fixedBody : Unary.Contract program fixed domain (answer nearest) 1 := by
  refine Unary.implement (id := "d1") (ret := .int) (nt := false) rfl rfl (by decide) ?_
  intro x _ hx cur a lookup load
  unfold domain at hx
  have biased : Fits (x + 128) := by unfold Fits; omega
  have val : answer nearest x = .num (((x + 128) + (x + 128) / 256) / 256) := by
    unfold answer nearest
    congr 1
    omega
  rw [val]
  refine shr8 (Γ := single "d1" x) rfl rfl ?_ ?_ cur ?_
  · refine Reads.add rfl ⟨rfl,rfl,rfl⟩ ?_ (shr8 rfl rfl ?_ biased) ?_
    · exact Reads.add rfl ⟨rfl,rfl,rfl⟩ Reads.param (Reads.lit rfl) biased
    · exact Reads.add rfl ⟨rfl,rfl,rfl⟩ Reads.param (Reads.lit rfl) biased
    · unfold Fits; omega
  · unfold Fits; omega
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨a,lookup,load⟩

private theorem run {name : String} {f : Nat → Nat}
    (body : Unary.Contract program name domain (answer f) 1)
    (x : Nat) (hx : x < 65536) : Returns program name x (f x) := by
  obtain ⟨out,_,segment⟩ := body x (by unfold Fits; omega) (by unfold domain; omega)
    {} rfl (by decide) (by decide) ⟨.int,.prvalue,name⟩ [] []
  apply To.sound
  exact segment.trans (Segment.one rfl rfl)

theorem allInputs (x : Nat) (hx : x < 65536) :
    Returns program original x (approx255 x) :=
  run originalBody x hx

theorem correctedExact (x : Nat) (hx : x < 65536) :
    Returns program fixed x (nearest x) :=
  run fixedBody x hx

/-- Compare both obligations on the same run. No real step leaves a
    final state, so both obligations must stop at the same index. -/
theorem Returns.unique {p : Program} {name : String} {x a b : Nat}
    (first : Returns p name x a) (second : Returns p name x b) : a = b := by
  obtain ⟨ρ,hrun⟩ := first.1
  obtain ⟨m,hm,steps₁⟩ := first.2 ρ hrun
  obtain ⟨n,hn,steps₂⟩ := second.2 ρ hrun
  rcases Nat.lt_trichotomy m n with lt | rfl | gt
  · have step := (steps₂ m lt).1
    rw [hm] at step
    cases step
  · exact Int.ofNat_inj.mp (Outcome.normal.inj (State.final.inj (hm.symm.trans hn)))
  · have step := (steps₁ n gt).1
    rw [hn] at step
    cases step

private theorem original_iff (x y : Nat) (hx : x < 65536) :
    Returns program original x y ↔ approx255 x = y := by
  constructor
  · exact (allInputs x hx).unique
  · rintro rfl
    exact allInputs x hx

theorem exactFailures (x : Nat) :
    (x < 65536 ∧ ¬ Returns program original x (nearest x)) ↔
      ∃ k : Fin 128, x = exceptional k := by
  constructor
  · rintro ⟨hx,wrong⟩
    rw [original_iff _ _ hx] at wrong
    unfold nearest approx255 at wrong
    refine ⟨⟨x / 255 - 129, by omega⟩, ?_⟩
    dsimp [exceptional]
    omega
  · rintro ⟨k,rfl⟩
    have hx : exceptional k < 65536 := by unfold exceptional; omega
    rw [original_iff _ _ hx]
    unfold nearest approx255 exceptional
    omega

theorem result : Claim program := by
  refine ⟨fun x hx => ⟨allInputs x hx, ?_, correctedExact x hx⟩, exactFailures, ?_⟩
  · unfold nearest approx255
    omega
  · intro i j h
    unfold exceptional at h
    omega

end Rounding
