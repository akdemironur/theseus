import AppLibrary
import Contract
import Theseus.Header

namespace App
open Theseus Theseus.Logic

theorem implementation {p : Program} (link : Header.Linked library p) : Spec p := by
  intro n input doubled
  cpp_verify using link

end App
