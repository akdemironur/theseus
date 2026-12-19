import Theseus.Syntax

/-! Optional source labels for a native header import. The program index keeps
tables from different translations separate. Source correspondence has the
same trust boundary as the generated program. A label alone proves no lookup. -/
namespace Theseus

/-- For each top-level declaration the first entry describes the declaration
itself. Subsequent entries describe its members in declaration order. Tuples
contain Clang's declaration kind, spelling, ABI key and full type. -/
structure Declarations (_p : Program) where
  files : List (String × List (String × String × String × String))

end Theseus
