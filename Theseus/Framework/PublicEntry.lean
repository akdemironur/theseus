import Theseus.Logic.MainMode

/-! Open scalar and table clients using only the imported main block.
    The contract is checked again at the installed program. -/
namespace Theseus.Framework
open Logic

/-- The complete initial machine state, including both argument stacks. -/
def PublicEntry (p : Program) (body : Stmt) : Prop :=
  initial p = .live [.exec body, .endCall "main" .int] [] {}

namespace PublicEntry

variable {p : Program} {left right : Stmt} {ss : List Stmt} {answer : Int}

theorem unique (first : PublicEntry p left) (second : PublicEntry p right) : left = right := by
  have code := (State.live.inj (Eq.trans (Eq.symm first) second)).1
  exact Instr.exec.inj (List.cons.inj code).1

theorem begin (entry : PublicEntry p (.block ss))
    (body : Source.Main p (Memory.enter {}) ss answer) :
    VerifiedMain p (· = answer) (fun _ => False) :=
  Source.Main.begin entry body

/-- Only active inside the explicit scope. Both client planners use this boundary. -/
scoped macro_rules
  | `(tactic| cpp_main) =>
    `(tactic| (apply Theseus.Framework.PublicEntry.begin
               case entry => assumption))

/-- The emitter supplies a candidate AST. No provider fact is emitted. -/
def project (p : Program) : Except String Stmt := do
  let [fn] := p.funcs.filter (·.name == "main")
    | throw "expected one main function"
  unless fn.params.isEmpty && fn.result == .int && p.moduleLink.isNone do
    throw "expected a standalone integer entry"
  let .block ss := fn.body | throw "expected a block"
  return .block ss

def emit (p : Program) (name : Lean.Name) : IO Unit := do
  let entry ← IO.ofExcept (project p)
  IO.println "import Theseus.Declarations"
  IO.println ""
  IO.println s!"def {name} : Theseus.Stmt :="
  IO.println (repr entry).pretty

end PublicEntry
end Theseus.Framework
