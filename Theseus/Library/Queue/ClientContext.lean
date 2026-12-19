import Theseus.Library.Queue.ClientBranches
import Theseus.Library.Reverse.ClientCleanup

/-! The surviving state of a caller. Private queue storage is tracked by
its public footprint. Only the array and independent output object have
scalar layout constraints. -/

namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed

def Simple (b : Block) : Prop :=
  Reverse.Client.Plain b ∧ b.ty = some .int ∧ b.phase = .live ∧ b.owedAt = none

def order (d : Layout) (s : Site) (j : Nat) :=
  if d.outFirst then [s.root,j,s.base.block] else [j,s.root,s.base.block]

def Scoped (d : Layout) (s : Site) (j : Nat) (m : Memory) :=
  ∃ names, m.scopes = [{names,owned := order d s j, exits := [("",.loc s.loc)]},{}]

def Covers (s : Site) (j : Nat) (m : Memory) :=
  ∀ (k : Nat) b, m.blocks[k]? = some (some b) →
    s.ownsBlock k ∨ ((k = s.base.block ∨ k = j) ∧ Simple b)

structure Context (d : Layout) (s : Site) (j : Nat) (m : Memory) : Prop where
  outside : s.outside ⟨j,0⟩
  apart : j ≠ s.base.block
  start : s.base.index = 0
  receiver : m.lookup d.queue = .ok (.loc s.loc)
  output : m.lookup d.out = .ok (.loc ⟨j,0⟩)
  scopes : Scoped d s j m
  covers : Covers s j m

variable {d : Layout} {s : Site} {j n cost : Nat} {m out : Memory}
  {W : Nat → Prop} {V : View} {b : Block}

theorem Context.after (h : Context d s j m) (step : Changes m out cost W) :
    Context d s j out := by
  obtain ⟨names,sc⟩ := h.scopes
  refine ⟨h.outside,h.apart,h.start,?_,?_,⟨names,step.scopes.trans sc⟩,?_⟩
  · simpa [Memory.lookup,step.scopes] using h.receiver
  · simpa [Memory.lookup,step.scopes] using h.output
  intro k c hc
  by_cases old : k < m.blocks.size
  · have hv : m.blocks[k]? = some m.blocks[k] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[k] with
    | none => rw [eq] at hv; simp [step.dead k hv] at hc
    | some b =>
      rw [eq] at hv
      obtain ⟨cells,eq⟩ := step.shape k b hv
      cases Option.some.inj (Option.some.inj (hc.symm.trans eq))
      exact h.covers k b hv
  · have lt := (Array.getElem?_eq_some_iff.mp hc).choose
    simp [step.retired k (Nat.le_of_not_lt old) lt] at hc

theorem Context.away (h : Context d s j m) : ¬s.ownsBlock j := by
  have outside : j < s.root ∨ s.root + 4 < j := h.outside
  unfold Site.ownsBlock
  omega

theorem Context.simple (h : Context d s j m) (present : m.blocks[j]? = some (some b)) :
    Simple b := ((h.covers j b present).resolve_left h.away).2

theorem Context.actions (h : Context d s j m) (live : V.live s n m)
    (present : m.blocks[j]? = some (some b)) :
    m.actions = (if d.outFirst then [] else [("",.loc ⟨j,0⟩)]) ++ [("",.loc s.loc)] := by
  obtain ⟨names,sc⟩ := h.scopes
  obtain ⟨q,hq,phase⟩ := V.active live
  have output := (h.simple present).2.2.1
  have ne : j ≠ s.root := by
    have outside : j < s.root ∨ s.root+4 < j := h.outside
    omega
  have diff : (Value.loc s.loc == Value.loc ⟨j,0⟩) = false := by
    change (s.root == j && 0 == 0) = false
    simp [Ne.symm ne]
  have self : (Value.loc s.loc == Value.loc s.loc) = true := by
    change (s.root == s.root && 0 == 0) = true
    simp
  unfold Site.loc at diff self
  cases flag : d.outFirst <;>
    simp [Memory.actions,sc,order,flag,Site.loc,hq,phase,present,output,List.filter_cons,
      show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,diff,self]

end Theseus.Library.Queue.Client
