import Theseus.Frontend

/- Run the same translator as the CLI. See scripts/fixtures.py for the
   reproducible alpha-renaming and the command to refresh the Lean file. -/
def main (files : List String) : IO Unit := do
  for path in files do
    let p ← IO.ofExcept (← Theseus.loadProgram path)
    IO.println (repr p).pretty
    IO.println "---"
