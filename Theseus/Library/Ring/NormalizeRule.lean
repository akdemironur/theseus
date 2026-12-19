import Theseus.Library.Ring.CountRules
import Theseus.Library.Ring.Normalize
import Theseus.Logic.ObservedInvocation

/-! The wrapper borrows just the capacity cell. The returned
remainder is strictly in bounds for every positive capacity,
including one and powers of two. -/
noncomputable section
namespace Theseus.Library.Ring.Counts
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def borrowLimit (s : Counts) (γ : GName) (cap : Nat) : Assertion :=
  cell γ s.limit s.limitGen .ulong .live (.num cap)

variable {p : Program} {s : Counts} {γ : GName} {k : Code} {vs : Stack}
  {m : Memory} {cap : Nat}

theorem normalize_spec (link : Header.Linked library p) (live : s.live m)
    (pos : 0 < cap) (phase : Object.Ordinary k)
    (space : m.blocks.size + 7 ≤ 2^31) (index : Nat) :
    Invocation γ p normalizeName [.ptr s.loc,.num index] m (s.borrowLimit γ cap) k vs
      (retained m 7 (.num (index % cap : Nat)) (Tag.events (normBody m s.loc index))
        (s.borrowLimit γ cap)) := by
  obtain ⟨b,h⟩ := live
  obtain ⟨f,hf,hd⟩ := h.limit
  refine Invocation.observed h.receiver.runtime Indexed.agreement ?_
  rintro i order stack ⟨c,slot⟩ gathered
  exact normalize link h.receiver h.self ⟨f,s.limit,c,s.limitGen,hf,hd,slot⟩
    pos gathered phase space

theorem index_in_bounds (index : Nat) (pos : 0 < cap) : index % cap < cap :=
  Nat.mod_lt _ pos

end Theseus.Library.Ring.Counts
