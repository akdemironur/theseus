import Lean.Environment

/- Read direct imports from the submitted object files. This program records a
   module inventory only. Kernel checking is performed by leanchecker. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if let ["--closure", root] := args then
    let env ← importModules #[{module := root.toName}] {}
    for name in env.header.moduleNames do
      IO.println s!"{name}\t{← findOLean name}"
    return
  for arg in args do
    let module := arg.toName
    let file ← findOLean module
    let (data, _) ← readModuleData file
    IO.println s!"{module}\t{file}\t{data.constants.size}\t{String.intercalate " " (data.imports.toList.map (·.module.toString))}"
