import Imported
import Theseus.Behavior

/-! Compare two C++ helpers against nearest-integer division on every
    nonnegative 16-bit input. The two symbols belong to divide.cpp. -/
namespace Rounding
open Theseus

def original := "_Z10qt_div_255i"
def fixed := "_Z9correctedi"

def start (name : String) (x : Nat) : State :=
  .live [.invoke ⟨.int,.prvalue,name⟩ name [0]] [.num x] {}

def Returns (p : Program) (name : String) (x y : Nat) : Prop :=
  Behavior.MustReach p (start name x) (.final (.normal y))
    (fun s t => RollbackTrace.observe s t = [])

def nearest (x : Nat) := (x + 127) / 255
def approx255 (x : Nat) := (x + x / 256 + 128) / 256
def exceptional (k : Fin 128) := 33023 + 255 * k.val

/-- The domain counts integers. Distinct channel pairs can have the same product. -/
def Claim (p : Program) : Prop :=
  (∀ x, x < 65536 →
    Returns p original x (approx255 x) ∧
    (nearest x = approx255 x ∨ nearest x = approx255 x + 1) ∧
    Returns p fixed x (nearest x)) ∧
  (∀ x, (x < 65536 ∧ ¬ Returns p original x (nearest x)) ↔
    ∃ k : Fin 128, x = exceptional k) ∧
  Function.Injective exceptional

end Rounding
