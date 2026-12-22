import ChecksumLaw
import TurnTrace

/-! A checksum call has the same public ordered edits as a reversal.
The three caller-visible retirements additional to loop locals are
prev, count and sum. The head is a reference, not a new allocation. -/
namespace Theseus.Tests.SumProof
open Framework.Physical Logic Logic.Indexed Library Library.IntList InferTurn

def finishPlan (s : Site) (ops : List Atom) : List Atom :=
  (visible ops ++ [.write s.field 0]) ++ [.spend (3 + spent ops)]

def predict (s : Site) (xs : List Node) :=
  ((table s).script () xs).map (finishPlan s)

structure Certified (m out : Memory) (s : Site) (xs : List Node) (ops : List Atom) : Prop where
  planned : SumProof.predict s xs = some ops
  run : Edits m out ops
  covers : within (footprint s xs) ops
  exactCost : spent ops = 3+xs.length

variable {m out : Memory} {s : Site} {xs : List Node}

theorem project (h : Ready m s xs) (full : Ready out s xs.reverse)
    (residual : Residual m out s xs) : ∃ ops, Certified m out s xs ops := by
  let ops := exposed s xs ++ [.spend (3 + xs.length)]
  have run : Edits m (endpoint m s xs) ops :=
    (updates h.turn).thenDo (Edits.spend _ _)
  have permitted : within (footprint s xs) ops := by
    intro op mem
    rcases List.mem_append.mp mem with kept|last
    · exact bounded s xs op kept
    · obtain rfl := List.mem_singleton.mp last
      trivial
  have cost : spent ops = 3+xs.length := by
    rw [chargeAppend,noExtra,Nat.zero_add]
    simp [spent]
  have effect := changed run permitted
  rw [cost] at effect
  have eq := memoryEq full (ready h) residual (outside effect)
  refine ⟨ops,?_,eq.symm ▸ run,permitted,cost⟩
  unfold SumProof.predict
  rw [(summary s xs).1,Option.map_some,finishPlan,fee]
  rfl

theorem inferredFrame : FrameLaw := by
  intro m out s xs h full retained
  obtain ⟨_,certificate⟩ := SumProof.project h full retained
  rw [← certificate.exactCost]
  exact changed certificate.run certificate.covers

theorem undercharge (h : Ready m s xs) (full : Ready out s xs.reverse)
    (residual : Residual m out s xs) {ops : List Atom}
    (chosen : SumProof.predict s xs = some ops) : spent ops ≠ xs.length+2 := by
  obtain ⟨_,c⟩ := SumProof.project h full residual
  obtain rfl := Option.some.inj (chosen.symm.trans c.planned)
  rw [c.exactCost]
  omega

theorem preserve (h : Ready m s xs) (full : Ready out s xs.reverse)
    (residual : Residual m out s xs) {ops : List Atom} (chosen : SumProof.predict s xs = some ops)
    (p : Projection) (away : p.blocked ops = false) : p.Kept m out := by
  obtain ⟨_,cert⟩ := SumProof.project h full residual
  cases Option.some.inj (chosen.symm.trans cert.planned)
  exact cert.run.frame.protect _ away

theorem missingReceiver (s : Site) (xs : List Node) (W : Nat → Prop)
    (missing : ¬ W s.field.block) {ops : List Atom} (chosen : SumProof.predict s xs = some ops) :
    ¬ within W ops := by
  unfold SumProof.predict at chosen
  rw [(summary s xs).1,Option.map_some] at chosen
  cases Option.some.inj chosen
  intro ok
  exact missing (ok (.write s.field 0) (by simp [finishPlan]))

/-- Changing the generation of just the final store is impossible,
even with an arbitrary sequence of edits before it. -/
theorem staleGeneration (h : Ready m s xs) {out : Memory} (prefixOps : List Atom) (n : Nat) :
    ¬ Edits m out (prefixOps ++ [.write s.field (n+1),.spend (3+xs.length)]) := by
  intro proof
  obtain ⟨b,seen,gen⟩ := proof.support (a := s.field) (g := n+1)
    (.inr (by simp [writes]))
  have eq := Option.some.inj (Option.some.inj (seen.symm.trans h.field.present))
  rw [eq,h.field.gen] at gen
  omega

#print axioms preserve
#print axioms missingReceiver
#print axioms staleGeneration
#print axioms inferredFrame
#print axioms undercharge
end Theseus.Tests.SumProof
