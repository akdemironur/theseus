import Theseus.Header
import Theseus.Library.Search.Library
import Theseus.Library.Search.Syntax

/-! All four class specializations and eight function specializations
match one source dictionary. The call proof only needs lookup in the
linked program and never a bound on the search length from this table. -/
namespace Theseus.Library.Search

private def names (a : Nat) : Names :=
  ⟨"d" ++ toString a,"d" ++ toString (a+1),"d" ++ toString (a+2),"d" ++ toString (a+3)⟩

def Selection.symbols (c : Selection) : Symbols :=
  let j := match c with
    | .int2 => 0
    | .int4 => 1
    | .uint2 => 2
    | .uint4 => 3
  ⟨"d" ++ toString (2*j),"d" ++ toString (2*j+1), fun mode =>
    names ((if mode = .object then 8 else 24)+4*j)⟩

theorem Selection.fresh (c : Selection) : c.symbols.Fresh := by
  cases c <;> constructor
  all_goals first | decide | intro mode; cases mode <;> constructor <;> decide

set_option maxRecDepth 8192 in
theorem selected (c : Selection) : Matches library c.template c.symbols := by
  refine ⟨c.fresh,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | cases c <;> rfl | intro mode; cases mode <;> cases c <;> rfl

theorem Matches.link {h p : Program} {d : Template} {s : Symbols}
    (checked : Matches h d s) (linked : Header.Linked h p) : Matches p d s :=
  ⟨checked.shape,linked.record checked.range,linked.record checked.cursor,
   linked.function checked.read,linked.function checked.inc,
   linked.function checked.eq,linked.function checked.ne,
   fun mode => linked.function (checked.search mode)⟩

theorem linked {p : Program} (link : Header.Linked library p) (c : Selection) :
    Matches p c.template c.symbols := (selected c).link link

/-- Different local names cannot be used as witnesses for this exact
declaration, even where the operator has the same source location. -/
theorem reject_mixed_names :
    ¬ Matches library Selection.int2.template Selection.uint2.symbols := by
  intro wrong
  have eq := (selected .int2).eq.symm.trans wrong.eq
  have param := congrArg (fun f => f.params.map Param.id) (Option.some.inj eq)
  exact (by decide : ["this","d0"] ≠ ["this","d4"]) param

end Theseus.Library.Search
