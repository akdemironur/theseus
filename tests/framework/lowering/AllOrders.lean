import tests.framework.lowering.Profiles
import tests.framework.lowering.EntryChecked
import tests.framework.lowering.EntryComplete

namespace Theseus.Tests.Lowering.AllOrders
open Framework.Lower Framework.Lower.Entry EntryChecked

variable (site : String)

private theorem sumOf {x : Int} {o : Outcome} {a b : Nat}
    (proof : Profile (sum.entry (sumStore x)) o a b) :
    Complete program site (sumArg x) {} o (a+1) (b+1) :=
  complete sumDispatch rfl (by simp [Flat]) proof

private theorem findOf {v : Value} {o : Outcome} {a b : Nat}
    (proof : Profile (find.entry (findStore v)) o a b) :
    Complete program site (findArg ⟨1,0⟩) (findCaller v) o (a+1) (b+1) :=
  complete findDispatch rfl (by simp [Flat,findCaller]) proof

theorem sumTwo : Complete program site (sumArg 2) {} (.normal 2) 160 160 :=
  sumOf site Profiles.sumTwo

theorem findTwo :
    Complete program site (findArg ⟨1,0⟩) (findCaller (.num 2)) (.normal 2) 144 144 :=
  findOf site Profiles.findTwo

theorem sumFallback : Complete program site (sumArg 15) {} (.normal 14) 318 318 :=
  sumOf site Profiles.sumFallback

theorem findSkipped :
    Complete program site (findArg ⟨1,0⟩) (findCaller (.num 1)) (.normal 6) 282 282 :=
  findOf site Profiles.findSkipped

theorem uninitialized :
    Complete program site (findArg ⟨1,0⟩) (findCaller .uninit) (.fault missing) 41 38 :=
  findOf site Profiles.uninitialized

/-- The single-cost description misses the left-first path. The interval
description permits intermediate lengths that are also impossible. -/
theorem faultCosts :
    let start := call site (findArg ⟨1,0⟩) (findCaller .uninit)
    Steps program .all 38 start (.final (.fault missing)) ∧
    Steps program .all 41 start (.final (.fault missing)) ∧
    (∀ v, ¬ Steps program .all 39 start (.final v)) ∧
    (∀ v, ¬ Steps program .all 40 start (.final v)) ∧
    ∀ n z, ¬ Steps program .all n start (.final (.normal z)) := by
  have data := (uninitialized site).results
  refine ⟨(data _ _).mpr ⟨rfl,.inr rfl⟩,(data _ _).mpr ⟨rfl,.inl rfl⟩,?_,?_,?_⟩
  · intro v h
    have := ((data _ _).mp h).2
    omega
  · intro v h
    have := ((data _ _).mp h).2
    omega
  · intro n z h
    cases ((data _ _).mp h).1

#print axioms sumTwo
#print axioms findTwo
#print axioms sumFallback
#print axioms findSkipped
#print axioms uninitialized
#print axioms faultCosts
end Theseus.Tests.Lowering.AllOrders

/-! The final iteration reaches 14. At limit 14 the return is inside the
loop. At limit 15 the increment and failed retest precede the other return. -/
namespace Theseus.Tests.Lowering.EqualExit
open Framework.Lower Framework.Lower.Entry EntryChecked
open scoped Logic.Guard

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem sumLastProfile : Profile (sum.entry (sumStore 14)) (.normal 14) 309 309 := by
  refine Profile.checked [10,14,16,17,14,20,14,16,17,14,16,17,14,16,17,14,16] 29 29 ?_
  simp only [Profile.Checks]
  repeat' first | guard_eq | apply And.intro

variable (site : String)

theorem sumLast : Complete program site (sumArg 14) {} (.normal 14) 310 310 :=
  complete sumDispatch rfl (by simp [Flat]) sumLastProfile

/-- The two results coincide, but exchanging their costs is impossible
for every evaluation order and every candidate final outcome. -/
theorem distinctCosts :
    let inside := call site (sumArg 14) {}
    let afterLoop := call site (sumArg 15) {}
    Steps program .all 310 inside (.final (.normal 14)) ∧
    Steps program .all 318 afterLoop (.final (.normal 14)) ∧
    (∀ v, ¬ Steps program .all 318 inside (.final v)) ∧
    (∀ v, ¬ Steps program .all 310 afterLoop (.final v)) := by
  have hit := (sumLast site).results
  have miss := (AllOrders.sumFallback site).results
  refine ⟨(hit _ _).mpr ⟨rfl,.inl rfl⟩,(miss _ _).mpr ⟨rfl,.inl rfl⟩,?_,?_⟩
  · intro v h
    have := ((hit _ _).mp h).2
    omega
  · intro v h
    have := ((miss _ _).mp h).2
    omega

#print axioms sumLastProfile
#print axioms sumLast
#print axioms distinctCosts
end Theseus.Tests.Lowering.EqualExit
