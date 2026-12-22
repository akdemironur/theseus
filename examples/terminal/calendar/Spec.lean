import Imported
import Theseus.Framework.UnaryCall

open Theseus Theseus.Framework
namespace App

/-- Cumulative count in mathematical integers. -/
def D (y : Int) : Int := y / 4 - y / 100 + y / 400

def leap (y : Int) : Bool := decide (D y - D (y - 1) = 1)

abbrev allowed (y : Int) : Prop := 1 ≤ y ∧ y ≤ 2147483647

theorem nonempty : allowed 2000 := by decide

def Provider (p : Program) (key : String) : Prop :=
  Unary.Contract p key allowed (fun y => boolean (leap y)) 1

def target := symbol

def Claim (p : Program) : Prop := Provider p symbol

end App
