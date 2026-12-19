import CountedClient
import CountedBody
import CountedDebit
open Theseus Theseus.Logic
namespace Budget

theorem verified : VerifiedMain program (· = 16) (fun _ => False) :=
  Linked.link debit settle client

end Budget
