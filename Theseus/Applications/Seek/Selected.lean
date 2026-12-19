import Theseus.Framework.Projection
import Theseus.Library.Search.Syntax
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

theorem selected (c : Selection) : Matches library c.template (symbols c) := by
  refine ⟨distinct c,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | cases c <;> rfl | intro mode; cases mode <;> cases c <;> rfl

theorem instantiated {p : Program} (link : Header.Linked library p) (c : Selection) :
    Matches p c.template (symbols c) :=
  let h := selected c
  ⟨h.shape,link.record h.range,link.record h.cursor,link.function h.read,link.function h.inc,
    link.function h.eq,link.function h.ne,fun mode => link.function (h.search mode)⟩

theorem reject_mixed_names : ¬ Matches library Selection.int2.template (symbols .uint2) := by
  intro wrong
  have eq := (selected .int2).eq.symm.trans wrong.eq
  have params := congrArg (fun f => f.params.map Param.id) (Option.some.inj eq)
  exact (by decide : (Source.equal Selection.int2.template (symbols .int2).equal).params.map Param.id ≠
    (Source.equal Selection.int2.template (symbols .uint2).equal).params.map Param.id) params

end Theseus.Applications.Seek
