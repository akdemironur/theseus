import Theseus.Framework.FiniteAPI

namespace BitStack
open Theseus.Framework.Finite

inductive Command
  | push (bit : Bool)
  | pop
  | size
  deriving DecidableEq

def bit : Bool → Int
  | false => 0
  | true => 1

def encode : List Bool → Int
  | [] => 1
  | x :: xs => 2 * encode xs + bit x

def transition : Command → List Bool → List Bool × Int
  | .push x, xs => if xs.length < 2 then (x :: xs, 1) else (xs, 0)
  | .pop, [] => ([], 2)
  | .pop, x :: xs => (xs, bit x)
  | .size, xs => (xs, xs.length)

def api : Model (List Bool) Command where
  raw := 0
  states := [[],[false],[true],[false,false],[true,false],[false,true],[true,true]]
  code := encode
  initial := []
  create := "stack_open"
  created := 1
  actions := [.push false,.push true,.pop,.size]
  name
    | .push false => "push_zero"
    | .push true => "push_one"
    | .pop => "stack_pop"
    | .size => "stack_size"
  next := transition
  release := "stack_close"
  released _ := 0

def answer : Int := 20120111

end BitStack
