import Theseus.Framework.Shift
import Theseus.Framework.TransportMemory

/-! A backwards certificate for the machine region of a relocated method.
    The empty source suffix is the only live cut. Terminals are allowed
    here because the source segment independently requires a live endpoint.
    Every other vertex checks the complete ordered successor list. -/
noncomputable section
namespace Theseus.Framework.Transport
open CoreLife (outgoing)

inductive Region (d : Shift) (p q : Program) (k : Code) : State → Prop where
  | cut : Region d p q k (.live [] vs m)
  | halt : Region d p q k (.final o)
  | step (edge : Edge d.action k p q (.live (i :: code) vs m))
      (tail : ∀ t ∈ outgoing p (.live (i :: code) vs m), Region d p q k t) :
      Region d p q k (.live (i :: code) vs m)

namespace Region
variable {d : Shift} {p q : Program} {k code : Code} {vs : Stack} {m : Memory}
  {i : Instr} {u : State}

theorem closed : Closed p (Region d p q k) := by
  intro op rest xs mem h
  cases h with | step _ tail => exact tail

theorem embeds : Embeds d.action k p q (Region d p q k) := by
  intro op rest xs mem h
  cases h with | step edge _ => exact edge

theorem one (edge : Edge d.action k p q (.live (i :: code) vs m))
    (next : outgoing p (.live (i :: code) vs m) = [u])
    (tail : Region d p q k u) :
    Region d p q k (.live (i :: code) vs m) := by
  apply step edge
  rw [next]
  simpa using tail

theorem barrier (tail : Region d p q k (.live code vs m)) :
    Region d p q k (.live (.barrier :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem drop (tail : Region d p q k (.live code vs.tail m)) :
    Region d p q k (.live (.drop :: code) vs m) :=
  one ⟨rfl,fun _ _ => rfl⟩ rfl tail

theorem leave (none : m.actions = []) (tail : Region d p q k (.live code vs m.leave)) :
    Region d p q k (.live (.leave :: code) vs m) := by
  refine one (u := .live (.expire :: code) vs m)
    (d.action.leaveEdge p q k code vs m rfl rfl (fun _ _ => rfl)) ?_
    (one (d.action.expireEdge p q k code vs m rfl) rfl tail)
  change [State.live (cleanupCode m ++ code) vs m] = _
  rw [cleanupCode,none]
  rfl

end Region
end Theseus.Framework.Transport
