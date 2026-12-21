import tests.framework.lowering.EntryReflect
import tests.framework.lowering.EntryChecked

namespace Theseus.Tests.Lowering.EntryChecked
open Framework Framework.Lower Framework.Lower.Entry

theorem sumStepsIff {site : String} {x : Int} {m : Memory} {n : Nat} {u : State}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (sumArg x) m)) :
    Steps program .all n (call site (sumArg x) m) u ↔
    ∃ s, FromCall site (sumArg x) m n s ∧ image site (sumArg x) m s = u :=
  Entry.steps_iff sumDispatch runtime flat safe

theorem sumFinalIff {site : String} {x : Int} {m : Memory} {n : Nat} {out : Outcome}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (sumArg x) m)) :
    Steps program .all n (call site (sumArg x) m) (.final out) ↔
    FromCall site (sumArg x) m n (.afterBind (.final out)) :=
  Entry.final_iff sumDispatch runtime flat safe

theorem sumOutcomesIff {site : String} {x : Int} {m : Memory} {out : Outcome}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (sumArg x) m)) :
    Reaches program .all (call site (sumArg x) m) (.final out) ↔
    ∃ n, FromCall site (sumArg x) m n (.afterBind (.final out)) :=
  Entry.outcomes_iff sumDispatch runtime flat safe

theorem findStepsIff {site : String} {a : Addr} {m : Memory} {n : Nat} {u : State}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (findArg a) m)) :
    Steps program .all n (call site (findArg a) m) u ↔
    ∃ s, FromCall site (findArg a) m n s ∧ image site (findArg a) m s = u :=
  Entry.steps_iff findDispatch runtime flat safe

theorem findFinalIff {site : String} {a : Addr} {m : Memory} {n : Nat} {out : Outcome}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (findArg a) m)) :
    Steps program .all n (call site (findArg a) m) (.final out) ↔
    FromCall site (findArg a) m n (.afterBind (.final out)) :=
  Entry.final_iff findDispatch runtime flat safe

theorem findOutcomesIff {site : String} {a : Addr} {m : Memory} {out : Outcome}
    (runtime : m.inConstant = false) (flat : Flat m)
    (safe : ScalarOrders (first site (findArg a) m)) :
    Reaches program .all (call site (findArg a) m) (.final out) ↔
    ∃ n, FromCall site (findArg a) m n (.afterBind (.final out)) :=
  Entry.outcomes_iff findDispatch runtime flat safe

#print axioms sumStepsIff
#print axioms sumFinalIff
#print axioms sumOutcomesIff
#print axioms findStepsIff
#print axioms findFinalIff
#print axioms findOutcomesIff

end Theseus.Tests.Lowering.EntryChecked
