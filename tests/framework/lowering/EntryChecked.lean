import tests.framework.lowering.EntryProof
import tests.framework.lowering.Check

namespace Theseus.Tests.Lowering.EntryChecked
open Framework Framework.Lower Framework.Lower.Entry

/-- Preserve the exact looked-up definition before crossing the checked lowering. -/
private theorem checkedDispatch {p : Program} {root : Lean.Name} {f : Fn} {field : Binder}
    {d : Definition p} {read : Lower.Read} {orders : List Lower.Order}
    (c : Certificate p root f field d read orders)
    (found : p.funcs.find? (·.name == f.key) = some d.fn)
    (ordinary : isVirtual f.key = false) (free : (f.param.id == "this") = false) :
    Dispatch p f :=
  ⟨found.trans (congrArg some c.selected),ordinary,free⟩

theorem sumDispatch : Dispatch program sum := checkedDispatch sumOK rfl rfl rfl
theorem findDispatch : Dispatch program find := checkedDispatch findOK rfl rfl rfl

def sumArg (x : Int) : Actual sum := .byValue rfl x
def findArg (a : Addr) : Actual find := .byRef rfl a

theorem sumFromCall {site : String} {x : Int} {m : Memory} {n : Nat} {s : Point}
    (runtime : m.inConstant = false) (flat : Flat m)
    (path : FromCall site (sumArg x) m n s) :
    Steps program .all n (call site (sumArg x) m) (image site (sumArg x) m s) ∧
    Ledger.Walk program .all (call site (sumArg x) m) [] (image site (sumArg x) m s) :=
  Entry.simulate sumDispatch runtime flat path

theorem findFromCall {site : String} {a : Addr} {m : Memory} {n : Nat} {s : Point}
    (runtime : m.inConstant = false) (flat : Flat m)
    (path : FromCall site (findArg a) m n s) :
    Steps program .all n (call site (findArg a) m) (image site (findArg a) m s) ∧
    Ledger.Walk program .all (call site (findArg a) m) [] (image site (findArg a) m s) :=
  Entry.simulate findDispatch runtime flat path

/-- No caller-side scalar slot or field value hypothesis for this dispatch.
    A null glvalue faults at the invocation, before execution of the body. -/
theorem nullReference (site : String) (m : Memory) (runtime : m.inConstant = false) :
    Step program .all (.live [.invoke (intR site) find.key [0]] [.loc ⟨0,0⟩] m)
      (.final (.fault (.ub (site ++ ": " ++ "null pointer")))) :=
  Entry.dispatch findDispatch runtime site (findArg ⟨0,0⟩)

theorem noRoom (site : String) (m : Memory) (x : Int)
    (runtime : m.inConstant = false) (full : m.blocks.size ≥ 2^31) :
    Step program .all (.live [.invoke (intR site) sum.key [0]] [.num x] m)
      (.final (.fault (.unsupported (site ++ ": " ++ "abstract allocation limit")))) := by
  have eq : prepare m (sumArg x) = .error (.unsupported "abstract allocation limit") :=
    ite_eq_left full
  have step := Entry.dispatch sumDispatch runtime site (sumArg x)
  rw [Entry.first,eq] at step
  exact step

#print axioms sumFromCall
#print axioms findFromCall
#print axioms nullReference
#print axioms noRoom
end Theseus.Tests.Lowering.EntryChecked
