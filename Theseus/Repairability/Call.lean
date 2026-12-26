import Theseus.Control

namespace Theseus.Repairability

abbrev Key := String × List Int
abbrev Act := Int × List Int
abbrev Lens := State → Option (Key × (Act → Option State))

/-- An invocation after argument evaluation, before entering the editable body. -/
structure Call where
  name : String
  args : Stack
  k : Code
  rest : Stack
  mem : Memory

def callAt (names : List String) : State → Option Call
  | .live (.invoke _ name order :: k) vs m =>
    if names.contains name then
      let (args,rest) := gather order vs
      some ⟨name,args,k,rest,m⟩
    else none
  | _ => none

def Call.scalars (c : Call) : Option (List Int) :=
  c.args.mapM fun v => match v with
    | .num n => some n
    | _ => none

def Call.key (c : Call) : Option (String × List Int) :=
  c.scalars.map (c.name, ·)

/-- Resume at the caller's continuation, abstracting callee-private storage. -/
def Call.resume (c : Call) (r : Int) : State :=
  .live c.k (.num r :: c.rest) c.mem

def scalarLens (names : List String) : Lens := fun s => do
  let c ← callAt names s
  let key ← c.key
  return (key, fun a => if a.2.isEmpty then some (c.resume a.1) else none)

end Theseus.Repairability
