import Theseus.Syntax

namespace Theseus.Repairability

/-- Edit only the declared bodies. Every occurrence of a name shares one
replacement, including calls reached on another input or evaluation order. -/
def replaceBodies (p : Program) (names : List String) (body : String → Stmt) : Program :=
  { p with funcs := p.funcs.map fun f =>
      { f with body := if names.contains f.name then body f.name else f.body } }

end Theseus.Repairability
