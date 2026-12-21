import DebitOne

namespace Debit
open Theseus Logic Framework.SpecCheck

cpp_check_spec survived on source against exactly checks (.survival 5 1) :=
  by cpp_spec [paid, exactly, Fits, target]

end Debit
