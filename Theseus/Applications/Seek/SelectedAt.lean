import Theseus.Framework.LabelMode
import Theseus.Applications.Seek.Sites
import Theseus.Library.Search.Library

/-! Read declaration names from the selected overloads. Exact matching
includes both loop bodies, every operator, positions and field layout. -/
namespace Theseus.Applications.Seek
open Library.Search
open Framework.Part

def binders (d : Template) (mode : Mode) : Query Names := do
  let fn := (← Framework.definition library (d.fn mode)).fn
  let a ← formal fn 0
  let b ← formal fn 1
  let i ← binding (← statement fn.body 0)
  let j ← binding (← statement fn.body 1)
  return ⟨a.id,b.id,i.1.id,j.1.id⟩

def readSymbols (d : Template) : Query Symbols := do
  let eq ← formal (← Framework.definition library d.opEq).fn 1
  let ne ← formal (← Framework.definition library d.opNe).fn 1
  let raw ← binders d .raw
  let cursor ← binders d .object
  return ⟨eq.id,ne.id,fun | .raw => raw | .object => cursor⟩

def symbols : Selection → Symbols
  | .int2 => cpp_select% (readSymbols Selection.int2.template)
  | .int4 => cpp_select% (readSymbols Selection.int4.template)
  | .uint2 => cpp_select% (readSymbols Selection.uint2.template)
  | .uint4 => cpp_select% (readSymbols Selection.uint4.template)

theorem distinct (c : Selection) : (symbols c).Fresh := by
  cases c <;> constructor
  all_goals first | decide | intro mode; cases mode <;> constructor <;> decide

/-- A candidate table derived from *all* operator and algorithm bodies.
    A shared source marker must be the same at every use. The final equality
    check remains necessary even on success. -/
def locationTable (c : Selection) : Framework.Sites.Pairing := do
  let d := c.template
  let n := symbols c
  let schemas := [Source.deref d,Source.increment d,Source.equal d n.equal,
    Source.unequal d n.unequal,Source.algorithm d (n.locals .raw) .raw,
    Source.algorithm d (n.locals .object) .object]
  let bodies ← schemas.mapM fun ref => do
    return (← Framework.definition library ref.name).fn.body
  Framework.Sites.compareSites (schemas.map (·.body)) bodies

@[instance_reducible] def locate (table : Framework.Sites.Table) : Labels :=
  ⟨fun site => (Framework.Sites.find table site).getD site⟩

@[instance_reducible] def locations : Selection → Labels
  | .int2 => locate (cpp_sites% (locationTable .int2))
  | .int4 => locate (cpp_sites% (locationTable .int4))
  | .uint2 => locate (cpp_sites% (locationTable .uint2))
  | .uint4 => locate (cpp_sites% (locationTable .uint4))

set_option maxHeartbeats 2000000 in
theorem selectedAt (c : Selection) : @MatchesAt (locations c) library c.template (symbols c) := by
  letI := locations c
  refine ⟨distinct c,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try (intro mode; cases mode)
  all_goals cases c <;> cpp_match_definition

theorem instantiatedAt {p : Program} (link : Header.Linked library p) (c : Selection) :
    @MatchesAt (locations c) p c.template (symbols c) :=
  letI := locations c
  let h := selectedAt c
  ⟨h.shape,link.record h.range,link.record h.cursor,link.function h.read,link.function h.inc,
    link.function h.eq,link.function h.ne,fun mode => link.function (h.search mode)⟩

end Theseus.Applications.Seek
