import DebitSource

/-! The concrete debit entry supplies a valid location. An opaque notice
cannot acquire a verdict by its spelling, even under the real namespace. -/

namespace Theseus.Framework.SpecCheck
opaque Notice.contractCounterexample : Notice := .timeout
opaque Notice.Nested.unsupported : Notice := .heuristicWarning
end Theseus.Framework.SpecCheck

namespace Debit.Tags
open Theseus.Framework.SpecCheck

/-- error: expected a constructor of Notice -/
#guard_msgs in
cpp_check_spec on source against weak reports Notice.contractCounterexample

/-- error: expected a constructor of Notice -/
#guard_msgs in
cpp_check_spec on source against weak reports Notice.Nested.unsupported

/-- A transparent alias should report the underlying notice. -/
def delayed : Notice := .timeout

/-- info: {"checked":false,"contract":"weak","key":"_Z5debitRi","query":"diagnostic","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"unknownEquivalence","theorem":null} -/
#guard_msgs in
cpp_check_spec on source against weak reports .unknownEquivalence

/-- info: {"checked":false,"contract":"weak","key":"_Z5debitRi","query":"diagnostic","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"unsupported","theorem":null} -/
#guard_msgs in
cpp_check_spec on source against weak reports .unsupported

/-- info: {"checked":false,"contract":"weak","key":"_Z5debitRi","query":"diagnostic","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"incompleteSearch","theorem":null} -/
#guard_msgs in
cpp_check_spec on source against weak reports .incompleteSearch

/-- info: {"checked":false,"contract":"weak","key":"_Z5debitRi","query":"diagnostic","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"timeout","theorem":null} -/
#guard_msgs in
cpp_check_spec on source against weak reports delayed

/-- info: {"checked":false,"contract":"weak","key":"_Z5debitRi","query":"diagnostic","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"heuristicWarning","theorem":null} -/
#guard_msgs in
cpp_check_spec on source against weak reports .heuristicWarning

/-- info: {"checked":true,"contract":"impossible","key":"_Z5debitRi","query":"Test.inconsistent","site":"tests/framework/specification/debit.cpp:2:7","source":"source","status":"inconsistencyProved","theorem":"Debit.Tags.contradiction"} -/
#guard_msgs in
cpp_check_spec contradiction on source against impossible checks .inconsistent :=
  by cpp_spec [impossible]

end Debit.Tags
