import StackContract

namespace BitStack.Abstract
open Theseus.Framework.Finite

def encode : List Bool → Int
  | [] => 1
  | x :: xs => 2 * encode xs + bit x

def states : List (List Bool) :=
  [[],[false],[true],[false,false],[true,false],[false,true],[true,true]]

def api := contract.install states encode

end BitStack.Abstract
