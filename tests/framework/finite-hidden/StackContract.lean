import HiddenTable

namespace BitStack.Abstract
open Theseus.Framework.Finite

inductive Command
  | push (bit : Bool)
  | pop
  | size
  deriving DecidableEq

def bit : Bool → Int
  | false => 0
  | true => 1

def transition : Command → List Bool → List Bool × Int
  | .push x, xs => if xs.length < 2 then (x :: xs, 1) else (xs, 0)
  | .pop, [] => ([], 2)
  | .pop, x :: xs => (xs, bit x)
  | .size, xs => (xs, xs.length)

def contract : Contract (List Bool) Command where
  raw := 0
  initial := []
  create := "stack_open"
  created := 1
  actions := [.push false,.push true,.pop,.size]
  name := fun
    | .push false => "push_zero"
    | .push true => "push_one"
    | .pop => "stack_pop"
    | .size => "stack_size"
  next := transition
  release := "stack_close"
  released := fun _ => 0

end BitStack.Abstract
