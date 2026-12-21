import GuardMove
import GuardPop

/-! Change only the two spatial premises of each caller operation.
    The call semantics, frame update and short-circuit proof are shared. -/
noncomputable section
open Theseus Library Framework Framework.Automatic Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace GuardMove
open Unique Campaign
variable {V : Unique.View}

theorem byHand : Route V := by
  constructor
  · intro γ s h zs
    unfold Take
    iintro ⟨O,F⟩
    ihave ⟨H,K⟩ := lend $$ O
    iframe
  · intro γ s h zs
    iintro ⟨H,K,F⟩
    iframe F
    iapply K $$ %(targetOf h) H

theorem byScan : Route V := by
  constructor
  · intro γ s h zs
    cpp_spatial [@lend]
  · intro γ s h zs
    cpp_spatial

set_option theseus.traceSpatial true in
theorem byOrder : Route V := by
  constructor
  · intro γ s h zs
    cpp_ordered [@lend]
  · intro γ s h zs
    cpp_ordered

theorem manual (owners : Spec program V) : Complete program 27 := routed byHand owners
theorem scan (owners : Spec program V) : Complete program 27 := routed byScan owners
theorem ordered (owners : Spec program V) : Complete program 27 := routed byOrder owners

#print axioms manual
#print axioms scan
#print axioms ordered
end GuardMove

namespace GuardPop
open IntList Applications.Lists
variable {V : IntList.View}

theorem byHand : Route V := by
  constructor
  · intro γ s xs j F old
    unfold Take
    iintro ⟨R,S⟩
    ihave ⟨O,A⟩ := lendOutput $$ S
    ihave ⟨X,B⟩ := lendCell $$ O
    iframe
  · intro γ s xs j F x
    iintro ⟨⟨R,X⟩,B,A⟩
    ihave O := B $$ %x X
    iframe R
    iapply A $$ %x O

theorem byScan : Route V := by
  constructor
  · intro γ s xs j F old
    cpp_spatial [@lendOutput, @lendCell]
  · intro γ s xs j F x
    cpp_spatial

set_option theseus.traceSpatial true in
theorem byOrder : Route V := by
  constructor
  · intro γ s xs j F old
    cpp_ordered [@lendOutput, @lendCell]
  · intro γ s xs j F x
    cpp_ordered

theorem manual (owners : Spec program V) : Complete program 39 := routed byHand owners
theorem scan (owners : Spec program V) : Complete program 39 := routed byScan owners
theorem ordered (owners : Spec program V) : Complete program 39 := routed byOrder owners

#print axioms manual
#print axioms scan
#print axioms ordered
end GuardPop
