import tests.framework.lowering.Select
import Theseus.Framework.LowerCheck

namespace Theseus.Tests.Lowering
open Framework Framework.Lower

def sumRow : Lower.Read :=
  ⟨⟨"d2",sum.key,[1,1,0,0]⟩,⟨``program,[1,1,0,0]⟩,0,
    "tests/framework/lowering/loops.hpp:6:21","tests/framework/lowering/loops.hpp:6:21"⟩

def findRow : Lower.Read :=
  ⟨⟨"d5",find.key,[1,0,0,0]⟩,⟨``program,[0,1,0,0]⟩,1,
    "tests/framework/lowering/loops.hpp:16:21","tests/framework/lowering/loops.hpp:16:21"⟩

theorem sumSelection : Algorithm.Checked program (sum.schema field) := by
  refine ⟨rfl,?_,?_,by decide,?_,?_⟩
  · intro _ h; contradiction
  · intro _ h; contradiction
  · intro b hb
    change b ∈ [_,_,_] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  · intro h hh
    simp only [Fn.schema,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl <;> rfl

theorem findSelection : Algorithm.Checked program (find.schema field) := by
  refine ⟨rfl,?_,?_,by decide,?_,?_⟩
  · intro _ h; contradiction
  · intro r hr
    change r ∈ [_] at hr
    cases List.mem_singleton.mp hr
    rfl
  · intro b hb
    change b ∈ [_,_] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl <;> exact ⟨_,rfl⟩
  · intro h hh
    simp only [Fn.schema,List.mem_cons,List.not_mem_nil,or_false] at hh
    rcases hh with rfl|rfl <;> rfl

theorem sumOK : Certificate program ``program sum field sumDef sumRow [.left,.right] :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,sumSelection,rfl,rfl,rfl,rfl⟩

theorem findOK : Certificate program ``program find field findDef findRow [.left,.right] :=
  ⟨rfl,rfl,⟨rfl,rfl⟩,findSelection,rfl,rfl,rfl,rfl⟩

def sumCondition := sumOK.condition
def findCondition := findOK.condition

theorem sumSimulation {n : Nat} {m : Memory} {out : Config} (h : Flat m)
    (path : Prefix n (sum.entry m) out) :
    Steps program .all n (Certificate.start sumDef.fn m) out.image ∧
    Ledger.Walk program .all (Certificate.start sumDef.fn m) [] out.image :=
  sumOK.simulate h path

theorem findSimulation {n : Nat} {m : Memory} {out : Config} (h : Flat m)
    (path : Prefix n (find.entry m) out) :
    Steps program .all n (Certificate.start findDef.fn m) out.image ∧
    Ledger.Walk program .all (Certificate.start findDef.fn m) [] out.image :=
  findOK.simulate h path

#print axioms sumSimulation
#print axioms findSimulation
end Theseus.Tests.Lowering
