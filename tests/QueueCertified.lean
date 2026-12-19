import Theseus.Logic.CertifiedMethod
import Theseus.Library.Queue.Contract

/-! An ordinary sequential consumer and a suspended call use the same
abstract method. Neither needs access to the representation. -/
noncomputable section
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Queue
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Theseus.Library.Queue.View} {γ : GName} {m : Memory}
  {s : Site} {n : Nat} {i : Info} {a : Addr} {old : Int} {R : Assertion}

example (ops : CertifiedSpec p V) : Spec p V := ops.sequential

example (ops : CertifiedSpec p V) (away : s.outside a) (live : V.live s n m)
    (space : m.blocks.size + 1 ≤ 2^31) :
    heap γ m ∗ V.own s 0 n γ [] ∗ output a 0 old γ ∗ R ⊢ |==> (∃ out,
      ⌜To p (.live [.invoke i popName [0,1]] [.loc a,.ptr s.loc] m)
        (.live [] [boolean false] out) ∧ V.live s n out ∧ Changes m out 1 (popWrites s a [])⌝ ∗
      heap γ out ∗ V.own s 0 n γ [] ∗ output a 0 old γ ∗ R) :=
  (ops.pop s 0 n [] a 0 old away).segment (i := i) (order := [0,1])
    (stack := [.loc a,.ptr s.loc]) (k := []) (vs := []) rfl (fun _ _ => rfl) live space

-- A reversed stack with the original order cannot justify reference binding.
example : gather [0,1] [.ptr s.loc,.loc a] ≠ ([.ptr s.loc,.loc a],[]) := by
  intro h
  have bad : Value.loc a = .ptr s.loc := List.cons.inj (Prod.mk.inj h).1 |>.1
  contradiction

#print axioms Certified.segment
#print axioms Method.segment
#print axioms CertifiedSpec.sequential
