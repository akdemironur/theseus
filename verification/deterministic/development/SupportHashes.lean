import Lake.Build.Trace

/-! Compare the staged support objects with Lake's source and object entries.
The driver also pins every source, trace and object by SHA-256. -/
open Lake

def main (args : List String) : IO Unit := do
  let dir :: modules := args | throw (IO.userError "expected support directory")
  for name in modules do
    let base := name.replace "." "/"
    let src ← computeTextFileHash (base ++ ".lean")
    let obj ← computeBinFileHash (System.FilePath.mk dir / (base ++ ".olean"))
    IO.println s!"{name}\t{src.hex}\t{obj.hex}"
