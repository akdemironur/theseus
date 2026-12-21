import Theseus.Framework.Assembly
import Shift
import ScopePair
import Origin

/-! Both orders of the standalone headers. Neither source implements
    the other. All fields, parameters and locals move by a fixed amount. -/
namespace Blocks
open Theseus Framework Assembly Transport

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def inAB := align Pair.b Pair.ab 3 14
def inBA := align Pair.a Pair.ba 1 5

open Pair.ScopeTest

theorem ab : Joined id inAB Pair.a Pair.b Pair.ab :=
  ⟨rfl,rfl,by decide,by decide,checkA,checkB,checkAB,by decide +kernel,
    by decide +kernel,rfl,rfl,rfl⟩

theorem ba : Joined id inBA Pair.b Pair.a Pair.ba :=
  ⟨rfl,rfl,by decide,by decide,checkB,checkA,checkBA,by decide +kernel,
    by decide +kernel,rfl,rfl,rfl⟩

structure Certificate : Prop where
  files : AssemblyOrigin.Evidence
  left : Joined id inAB Pair.a Pair.b Pair.ab
  right : Joined id inBA Pair.b Pair.a Pair.ba
  allAB : covers id inAB Pair.a Pair.b Pair.ab = true
  allBA : covers id inBA Pair.b Pair.a Pair.ba = true

theorem checked : Certificate :=
  ⟨AssemblyOrigin.origins,ab,ba,by decide +kernel,by decide +kernel⟩

theorem injective :
    Function.Injective (relocate (a := Pair.a) (b := Pair.b) id inAB) ∧
    Function.Injective (relocate (a := Pair.b) (b := Pair.a) id inBA) :=
  ⟨checked.left.injective,checked.right.injective⟩

theorem total (x : String) :
    (x ∈ ids Pair.ab ↔ ∃ u : Local Pair.a ⊕ Local Pair.b, relocate id inAB u = x) ∧
    (x ∈ ids Pair.ba ↔ ∃ u : Local Pair.b ⊕ Local Pair.a, relocate id inBA u = x) :=
  ⟨coverage checked.allAB x,coverage checked.allBA x⟩

theorem advance : ShiftTest.a.Checked Pair.a Pair.ba ShiftTest.advance 0 1 1 6 :=
  checked.right.embeddings.2.method (l := 0) (j := 1) (s := ShiftTest.a) (d := ShiftTest.advance)
    (Binding.fresh _ _) rfl rfl rfl rfl rfl rfl rfl rfl ⟨.int,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl

theorem destroy : ShiftTest.b.Checked Pair.b Pair.ab ShiftTest.destroy 0 1 3 15 :=
  checked.left.embeddings.2.method (l := 0) (j := 1) (s := ShiftTest.b) (d := ShiftTest.destroy)
    (Binding.fresh _ _) rfl rfl rfl rfl rfl rfl rfl rfl ⟨.ptr .int,rfl⟩ ⟨rfl,rfl,rfl⟩ rfl

theorem noMain : (Binding.read Pair.ab "main").functions = [] ∧
    (Binding.read Pair.ba "main").functions = [] :=
  ⟨(ab.absent (key := "main") (by decide) (by decide)).1,
   (ba.absent (key := "main") (by decide) (by decide)).1⟩

#print axioms checked
#print axioms injective
#print axioms total
#print axioms ab
#print axioms ba
#print axioms advance
#print axioms destroy
#print axioms noMain
end Blocks
