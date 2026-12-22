import OwnerLaws

/-! The two clients differ in the destination's initial holding. Each
    constructor premise includes the exact continuation after setup. -/
namespace PublicUses
set_option trace.Theseus.client.search true
open Theseus Theseus.Library Owner Owner.Client

variable {p : Program} {a : Names} {V : View} {s d : Unique.Site}
  {m : Memory} {j u : Nat} {x y : Int}

theorem transfer {t : Plan} (ops : Use p a V)
    (start : Start p a V s d m j x none (t.code a s.id d.id tail))
    (yes : t.transfer.yes = true) (room : m.blocks.size + 5 ≤ 2^31) :
    Complete p x (m.blocks.size + 5) (disposed a s d) := by
  cpp_client

theorem recover {c : Recovery.Script} (ops : Use p a V)
    (start : Start p a V s d m j x (some (u,y)) (c.code a s d))
    (ok : Recovery.Legal c) (away : j ≠ u) (room : m.blocks.size + 15 ≤ 2^31) :
    Complete p c.n (m.blocks.size + 15) (Recovery.event a m ++ disposed a s d) := by
  cpp_client

#print axioms transfer
#print axioms recover

end PublicUses
