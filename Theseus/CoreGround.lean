import Theseus.CoreCheck

/-! A reflection helper exclusively for closed applications. It builds
the same local charts as the symbolic instruction and fork rules. A
cutoff fails. Neither the unbounded proof rules nor the prefix theorem
use this file. -/
namespace Theseus.CoreLife

def ground (p : Program) : Nat → Point → Bool
  | 0, _ => false
  | n+1, x => rule checks p x (ground p n)

theorem ground_sound (h : ground p n x = true) : Closed checks p x := by
  induction n generalizing x with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨ok,arms⟩ := rule_iff.mp h
    refine Region.fork ok fun t mem => ?_
    obtain ⟨y,edge,pass⟩ := arms t (mem_outgoing.mp mem)
    exact ⟨y,edge,ih pass⟩

end Theseus.CoreLife
