import Theseus.Library.Mini.Links
import Theseus.Library.Mini.AppendRules

open Theseus Theseus.Logic Theseus.Library.Mini

example : Append.Spec program concrete concretePlan Tracked.Members :=
  Append.implementation linked

example {m out : Memory} {s : Site} {q : Theseus.Library.Mini.State} {src : Item}
    (added : Library.Added m out 7 (q.touches s) (Append.nextItem m src).owns) :
    out.blocks[m.blocks.size]? = some none ∧ out.blocks[m.blocks.size+6]? = some none := by
  have size := added.size
  constructor <;> apply added.holes
  all_goals try simp only [Append.nextItem,Item.owns]
  all_goals omega

example {m : Memory} {s : Site} {q : Theseus.Library.Mini.State} {src : Item}
    (h : Ready m s q) : ¬ q.touches s (Append.nextItem m src).root :=
  Append.fresh (src := src) h _ (by simp [Item.owns])
