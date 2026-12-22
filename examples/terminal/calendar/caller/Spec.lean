import Imported
import Theseus.Framework.UnaryCall

open Theseus Theseus.Framework
namespace App

def D (y : Int) : Int := y / 4 - y / 100 + y / 400

def leap (y : Int) : Bool := decide (D y - D (y - 1) = 1)

abbrev allowed (y : Int) : Prop := 1 ≤ y ∧ y ≤ 2147483647

theorem nonempty : allowed 2000 := by decide

def Provider (p : Program) (key : String) : Prop :=
  Unary.Contract p key allowed (fun y => boolean (leap y)) 1

/-- Use the actual direct callee of the selected C++ client. The
implementation and invocation proofs require both lookups to succeed. -/
def target : String :=
  match program.funcs.find? (·.name == symbol) with
  | some { body := .block [.ret (some (.call _ key [_]))], .. } => key
  | _ => ""

/-- The outer and inner int parameters each consume one slot. -/
def Claim (p : Program) : Prop :=
  Unary.Contract p symbol allowed (fun y => boolean (leap y)) 2

end App
