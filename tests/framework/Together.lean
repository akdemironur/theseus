import Theseus.Framework.Automatic.Together
import Theseus.Applications.Mixed.ClassModels
import Theseus.Library.IntList.WithValue
import Theseus.Library.Unique.WithValue

/-! Open rule tests using clauses from the two existing translations.
No claim here that a combined C++ unit was imported or linked. -/
namespace Theseus.Tests.Together
open Applications.Mixed Framework.Automatic Library

variable {p : Program} {V : Class.Realization Chains.shape} {W : Class.Realization Owner.shape}

private def lists := statements IntList.withValue
private def owners := statements Unique.withValue

/-- Construct the list before the owner. Test the owner, then leave both
objects via the branch on the empty list. -/
private def guarded := lists.take 1 ++ (owners.drop 1).take 2 ++ (lists.drop 3).take 1

theorem guardedExit (entry : Entry p guarded)
    (storage : Together p (Class.table V) (Class.table W))
    (start : Class.DefaultCtor p V) (sibling : Class.DefaultCtor p W)
    (see : Class.Query p V Chains.vacant) (look : Class.Query p W Owner.target) :
    Complete p 1 := by
  cpp_client

/-- Both classes can also sit on the right of a larger inventory. -/
theorem rightExit {α : Type} {T : Table α} (entry : Entry p guarded)
    (storage : Together p T ((Class.table V).sum (Class.table W)))
    (start : Class.DefaultCtor p V) (sibling : Class.DefaultCtor p W)
    (see : Class.Query p V Chains.vacant) (look : Class.Query p W Owner.target) :
    Complete p 1 := by
  cpp_client

/-- Reverse declaration order. Insert into the list, inspect it, query
the older owner and return the oldest scalar. The newer scalar expires
before the first destructor. The oldest waits through both destructors. -/
private def interleaved :=
  owners.take 2 ++ lists.take 3 ++ (lists.drop 3).take 1 ++ owners.drop 2

theorem mixed (entry : Entry p interleaved)
    (storage : WithInt p ((Class.table W).sum (Class.table V)))
    (start : Class.DefaultCtor p V) (sibling : Class.DefaultCtor p W)
    (push : Class.IntCall p V Chains.insert)
    (see : Class.Query p V Chains.vacant) (look : Class.Query p W Owner.target) :
    Complete p 42 := by
  cpp_client

example (entry : Entry p interleaved)
    (both : Together p (Class.table W) (Class.table V))
    (start : Class.DefaultCtor p V) (sibling : Class.DefaultCtor p W)
    (push : Class.IntCall p V Chains.insert)
    (see : Class.Query p V Chains.vacant) (look : Class.Query p W Owner.target) :
    Complete p 42 :=
  mixed entry both.withInt start sibling push see look

example {α β : Type} (T : Table α) (U : Table β) (a : Scalar.Item) :
    Scalar.scheduled (T.sum U) [.inr a] ∧ ¬((T.sum U).sum Scalar.table).ordered [.inr a] :=
  ⟨rfl,by intro h; cases h⟩

/--
error: unsolved goals
case «examples/library/unique_value.cpp:7:10»
p : Program
V : Class.Realization Chains.shape
W : Class.Realization Owner.shape
entry : Entry p interleaved
storage : WithInt p ((Class.table W).sum (Class.table V))
start : Class.DefaultCtor p V
sibling : Class.DefaultCtor p W
push : Class.IntCall p V Chains.insert
see : Class.Query p V Chains.vacant
look : Class.Query p W Owner.target
⊢ 42 = 41
-/
#guard_msgs in
example (entry : Entry p interleaved)
    (storage : WithInt p ((Class.table W).sum (Class.table V)))
    (start : Class.DefaultCtor p V) (sibling : Class.DefaultCtor p W)
    (push : Class.IntCall p V Chains.insert)
    (see : Class.Query p V Chains.vacant) (look : Class.Query p W Owner.target) :
    Complete p 41 := by
  cpp_client
  change (42 : Int) = 41

/-- The original translation still verifies with another law table
available. That table has no live instances in this client. -/
theorem native {α : Type} {T : Table α}
    (storage : WithInt IntList.withValue ((Class.table V).sum T))
    (start : Class.DefaultCtor IntList.withValue V)
    (push : Class.IntCall IntList.withValue V Chains.insert)
    (see : Class.Query IntList.withValue V Chains.vacant) :
    Complete IntList.withValue 41 := by
  cpp_client

/-- error: multiple matching operation rules -/
#guard_msgs in
example (storage : WithInt IntList.withValue ((Class.table V).sum (Class.table V)))
    (start : Class.DefaultCtor IntList.withValue V) : Complete IntList.withValue 41 := by
  cpp_automatic_start
  apply Run.step
  focus cpp_apply_operation

end Theseus.Tests.Together
