import Theseus.Header
import Theseus.Library.RefArray.Library
import Theseus.Library.RefArray.Syntax

/-! Clang selects the class, method and function specializations in the
selection header. Lean checks their complete translated bodies, layouts
and names against one abstract dictionary. The four checks below make
no assumption about translation of further instantiations. -/
namespace Theseus.Library.RefArray

def Selection.symbols : Selection → Symbols
  | .int2 => ⟨"d35","d37","d47","d48"⟩
  | .int4 => ⟨"d38","d40","d49","d50"⟩
  | .tracked2 => ⟨"d41","d43","d51","d52"⟩
  | .tracked4 => ⟨"d44","d46","d53","d54"⟩

theorem Selection.fresh (c : Selection) : c.symbols.Fresh := by
  cases c <;> constructor <;> decide

set_option maxRecDepth 8192 in
theorem selected (c : Selection) : Matches library c.template c.symbols := by
  refine ⟨c.fresh,?_,?_,?_,?_,?_,?_⟩
  · cases c <;> decide
  all_goals cases c <;> rfl

theorem Matches.link {h p : Program} {d : Template} {s : Symbols}
    (checked : Matches h d s) (linked : Header.Linked h p) : Matches p d s :=
  ⟨checked.shape,checked.capacity,linked.record checked.record,linked.function checked.size,
   linked.function checked.atRef,linked.function checked.slot,linked.function checked.exchange⟩

theorem linked {p : Program} (link : Header.Linked library p) (c : Selection) :
    Matches p c.template c.symbols := (selected c).link link

theorem reject_mixed_names :
    ¬ Matches library Selection.int2.template Selection.tracked4.symbols := by
  intro wrong
  have eq := (selected .int2).exchange.symm.trans wrong.exchange
  have param := congrArg (fun f => f.params.map Param.id) (Option.some.inj eq)
  exact (by decide : ["d47"] ≠ ["d53"]) param

end Theseus.Library.RefArray
