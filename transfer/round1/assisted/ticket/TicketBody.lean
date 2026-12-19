import Theseus.Framework.Automatic.Series
import TicketModel
import Library
import Theseus.Framework
import TicketStart
import TicketCall

namespace Transfer
open Theseus Theseus.Framework.Automatic

theorem ticketProvider {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Ticket.shape, WithInt p (Class.table V) ∧
      Class.DefaultCtor p V ∧ Class.IntCall p V Ticket.exchange ∧ Class.Query p V Ticket.vacant := by
  exact ⟨Ticket.rep,⟨Ticket.discharge link⟩,Ticket.create link,Ticket.perform link,Ticket.inspect link⟩

/-- Any admitted prefix, regardless of its length or positions. The same
view supplies construction, continuation, observations and cleanup. -/
theorem ticketHistory {p : Program} (link : Header.Linked library p) :
    ∃ V : Class.Realization Ticket.shape, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.Query p V Ticket.vacant ∧
      ∀ (id : String) (root : Nat) (s t : Class.Cursor Ticket.Model) (last : End) (code tail : List Stmt) (z : Int),
        Class.Cursor.fold Ticket.shape Ticket.exchange Ticket.vacant id s code = some t →
        Run (Class.table V).book p last [t.binding id root] t.next tail z →
        Run (Class.table V).book p last [s.binding id root] s.next (code ++ tail) z := by
  obtain ⟨V,clean,start,step,read⟩ := ticketProvider link
  exact ⟨V,clean,start,read,fun _ _ _ _ _ _ _ _ => Class.Cursor.resume step read⟩

end Transfer
