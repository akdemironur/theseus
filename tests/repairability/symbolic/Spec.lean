import Imported
import Theseus.Repairability.Contract

open Theseus Theseus.Repairability
namespace App

def editable := ["_Z6repairi"]
def boundary := scalarLens editable
def exampleAt (name : String) (x y : Int) : State × Int :=
  (.live [.invoke ⟨.int,.prvalue,name⟩ name [0]] [.num x] {},y)

def examples : Cases :=
  [exampleAt "_Z7processi" 12 16, exampleAt "_Z7processi" 102 20,
   exampleAt "_Z5twicei" 2 3, exampleAt "_Z5chaini" 2 7]

def Claim (p : Program) := Impossible p editable examples boundary (fun a => a.2 = [])
end App
