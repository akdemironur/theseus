import tests.framework.lowering.EntryProof
import tests.framework.lowering.Direct

namespace Theseus.Tests.Lowering.EntryDirect
open Framework Framework.Lower Framework.Lower.Entry

private theorem sumFound : program.funcs.find? (·.name == sum.key) = some sumDef.fn := rfl
private theorem findFound : program.funcs.find? (·.name == find.key) = some findDef.fn := rfl

theorem sumDispatch : Dispatch program sum :=
  ⟨sumFound.trans (congrArg some Direct.sumBody),rfl,rfl⟩

theorem findDispatch : Dispatch program find :=
  ⟨findFound.trans (congrArg some Direct.findBody),rfl,rfl⟩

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

#print axioms sumFromCall
#print axioms findFromCall
end Theseus.Tests.Lowering.EntryDirect
