import ReceiptProfiles
import ReuseCount
import ReuseReset

namespace ReceiptCases
open Theseus Theseus.Framework.Revalidate

def proposal (caption : Profile) (p : Plan) (program : Program) (policy : Framework.Revalidate.Policy) :=
  let env : World Unit := ⟨program,policy,(),[]⟩
  File.propose caption (p := p) (p.capture env) (p.resolve env)

def dataA := proposal count Count.Replay.plan Pair.a Count.Replay.policy
def dataB := proposal reset OwnerReset.Replay.plan Pair.b OwnerReset.Replay.cfg

def write (proposal : Except String File) : IO Unit := do
  match proposal with
  | .ok f => IO.print f.render
  | .error err => throw (IO.userError err)

end ReceiptCases

def main : IO Unit := do
  ReceiptCases.write ReceiptCases.dataA
  ReceiptCases.write ReceiptCases.dataB
