import Theseus.Framework.Relabel
import Theseus.Library.Search.Syntax

/-! The original public dictionary is retained for the open comparison.
    Each new definition uses the original syntax with site parameters.
    The selected path instantiates every parameter from the native term. -/
namespace Theseus.Applications.Seek
open Library.Search Framework

class Labels where
  site : String → String

instance (priority := low) original : Labels := ⟨id⟩

namespace Marked
variable [s : Labels] (d : Template) (n : Names)

abbrev info (pos : String) (t : Ty) (cat := Cat.prvalue) : Info :=
  Sites.mark s.site (Source.info pos t cat)
abbrev raw (pos id : String) := Sites.remap s.site (Source.raw d pos id)
abbrev decay (pos : String) := Sites.remap s.site (Source.decay d n pos)
abbrev readField (pos : String) (t : Ty) (id : String) :=
  Sites.remap s.site (Source.readField d n pos t id)
abbrev endpoint (pos other id : String) := Sites.remap s.site (Source.endpoint d n pos other id)
abbrev receiver (base pos id : String) :=
  Sites.remap s.site (Source.address d base (Source.asConst d pos id))
abbrev init (m : Mode) := Sites.remapStmt s.site (Source.init d n m)
abbrev finish (m : Mode) := Sites.remapStmt s.site (Source.finish d n m)
abbrev more (m : Mode) := Sites.remap s.site (Source.more d n m)
abbrev current (m : Mode) := Sites.remap s.site (Source.current d n m)
abbrev mismatch (m : Mode) := Sites.remap s.site (Source.mismatch d n m)
abbrev test (m : Mode) := Sites.remap s.site (Source.test d n m)
abbrev step (m : Mode) := Sites.remap s.site (Source.step d n m)
abbrev loopBody (m : Mode) := Sites.remapStmt s.site (Source.loopBody d n m)
abbrev resultExpr (m : Mode) := Sites.remap s.site (Source.resultExpr d n m)
abbrev algorithm (m : Mode) := Sites.function s.site (Source.algorithm d n m)
end Marked

structure MatchesAt [s : Labels] (p : Program) (d : Template) (δ : Symbols) : Prop where
  shape : δ.Fresh
  range : p.records.find? (·.name == d.rangeName) = some (Source.rangeRecord d)
  cursor : p.records.find? (·.name == d.cls) = some (Source.cursorRecord d)
  read : p.funcs.find? (·.name == d.opRead) = some (Sites.function s.site (Source.deref d))
  inc : p.funcs.find? (·.name == d.opInc) = some (Sites.function s.site (Source.increment d))
  eq : p.funcs.find? (·.name == d.opEq) = some (Sites.function s.site (Source.equal d δ.equal))
  ne : p.funcs.find? (·.name == d.opNe) = some (Sites.function s.site (Source.unequal d δ.unequal))
  search : ∀ mode, p.funcs.find? (·.name == d.fn mode) =
    some (Marked.algorithm d (δ.locals mode) mode)

theorem originalAt {p : Program} {d : Template} {δ : Symbols} (h : Matches p d δ) :
    @MatchesAt original p d δ := by
  refine ⟨h.shape,h.range,h.cursor,h.read,h.inc,h.eq,h.ne,?_⟩
  intro mode
  cases mode <;> exact h.search _

end Theseus.Applications.Seek
