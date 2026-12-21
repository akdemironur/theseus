import Theseus.Framework.PublicEntry
import Theseus.Library.Tutorial.Program

def main : IO Unit :=
  Theseus.Framework.PublicEntry.emit Theseus.Library.Tutorial.program `AwardCase.body
