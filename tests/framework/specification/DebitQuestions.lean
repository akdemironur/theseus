import DebitSource

namespace Debit
open Theseus Logic Framework.SpecCheck

cpp_check_spec contradiction on source against impossible checks .inconsistent :=
  by cpp_spec [impossible]

cpp_check_spec excludedFive on source against clipped checks (.excluded 5 6) :=
  by cpp_spec [clipped, exactly, Fits]

cpp_check_spec tooWeak on source against weak checks (.permission 5 2) :=
  by cpp_spec [weak, exactly, Fits]

/- All five notices report metadata only. These fixture requests exercise
    the diagnostic channel. They do not describe elapsed searches. -/
section
cpp_check_spec on source against weak reports .unknownEquivalence
cpp_check_spec on source against weak reports .unsupported
cpp_check_spec on source against weak reports .incompleteSearch
cpp_check_spec on source against weak reports .timeout
cpp_check_spec on source against weak reports .heuristicWarning
end

end Debit
