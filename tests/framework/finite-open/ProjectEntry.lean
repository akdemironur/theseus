import StackProgram

/-! Emit only the imported entry statement. The link checks the actual
    initial state against this body before it may use the client. -/
open Theseus

def projectBody (p : Program) : Except String Stmt := do
  let [fn] := p.funcs.filter (·.name == "main")
    | throw "expected a unique main"
  unless fn.params.isEmpty && fn.result == .int && p.moduleLink.isNone do
    throw "expected a standalone integer entry"
  let .block ss := fn.body | throw "expected a block"
  return .block ss

def main : IO Unit := do
  let entry ← IO.ofExcept (projectBody BitStack.program)
  IO.println "import Theseus.Declarations"
  IO.println ""
  IO.println "def BitStack.entryBody : Theseus.Stmt :="
  IO.println (repr entry).pretty
