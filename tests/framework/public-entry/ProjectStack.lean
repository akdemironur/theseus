import Theseus.Framework.PublicEntry
import StackProgram

def main : IO Unit :=
  Theseus.Framework.PublicEntry.emit BitStack.program `StackCase.body
