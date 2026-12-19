import Theseus.Library.Mini.Links
import Theseus.Library.Mini.HistoryLink
import Theseus.Library.Mini.HistoryScript

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris

example : History.Spec program concrete concretePlan Tracked.Members :=
  History.implementation linked

example {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {γ : GName}
    {k : Code} {vs : Stack} {es : List History.Call} {ops : List History.Op}
    (ready : History.Ready concrete concretePlan s m q b)
    (admissible : History.Admits program concrete concretePlan Tracked.Members s m q b es ops)
    (phase : Object.Ordinary k) (free : History.Free m k)
    (space : m.blocks.size + History.slots q.size ops.length ≤ 2^31) :
    Rule γ program (.live (.exec (.seq (History.commands es)) :: k) vs m)
      m (usingPlan concrete concretePlan γ s q b) k vs
      (History.result concrete concretePlan γ s m q b ops) :=
  History.block (History.implementation linked) ready admissible phase free space
