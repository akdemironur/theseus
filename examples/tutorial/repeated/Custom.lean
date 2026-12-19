import AppProgram
import Contract

namespace App
open Theseus Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)

noncomputable def OddMarker (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion :=
  iprop(⌜n % 2 = 1⌝ ∗ point γ a g n)

theorem markerView (n : Int) (odd : n % 2 = 1) : Source.Represents OddMarker n := by
  intro γ a g
  unfold OddMarker
  constructor
  · iintro H
    iframe
    ipureintro
    exact odd
  · iintro ⟨-, H⟩
    iexact H

theorem caller (spec : Spec program) : VerifiedMain program (· = 14) (fun _ => False) := by
  cpp_main
  cpp_local marker
  cpp_local credit
  cpp_use (spec 7 (by cpp_range)) framing marker as (markerView 11 (by decide))
  cpp_client_run

end App
