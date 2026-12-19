import Theseus.Applications.ReversePublic
import Theseus.Library.Reverse.Client

open Theseus Library.Reverse

theorem checks.openClient : type_of% (@Client.caller) := by
  intro p fn l entry spec
  cpp_client
