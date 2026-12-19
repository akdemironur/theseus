import Theseus.Applications.Seek.SelectedAt

/-! Compatibility with the exact locations of the launch dictionary. -/
namespace Theseus.Applications.Seek
open Library.Search

theorem selected (c : Selection) : Matches library c.template (symbols c) := by
  letI := locations c
  let actual := selectedAt c
  refine ⟨actual.shape,actual.range,actual.cursor,actual.read.trans ?_,actual.inc.trans ?_,
    actual.eq.trans ?_,actual.ne.trans ?_,?search⟩
  case search =>
    intro mode
    refine (actual.search mode).trans ?_
    cases mode <;> cases c <;> cpp_match_definition
  all_goals cases c <;> cpp_match_definition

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
