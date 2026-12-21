import RemoveFacts
import Theseus.Framework.PhysicalWalk
import tests.framework.PhysicalSearch

/-! Use one object-search activation for numeric progress and the physical
effect script. Only the first argument supplies the rank and paid equations. -/
noncomputable section
namespace Theseus.Tests.PhysicalScan
open Framework Framework.VC Framework.Physical Logic Logic.Indexed Library Library.Search
open Applications.Seek JointSearch Iris
open PropagationCases (profile)

variable {p : Program} {w : Window D} {m : Memory} {γ : GName}
  {xs : List Int} {k : Code} {vs : Stack} {z t : Mark}

def point (w : Window D) (xs : List Int) (z : Mark) : Propagation.Point :=
  ⟨xs.length, z.state - w.first, xs.length - z.rest.length, z.paid⟩

def fee (z : Mark) := if z.rest.isEmpty then 2 else 3

def bill (w : Window D) (m : Memory) (z : Mark) :=
  ((PhysicalSearch.table w m).cost z.state z.rest).getD 0

def Numeric (arm : Templates.Facts .scan) (w : Window D) (xs : List Int) (z : Mark) :=
  w.first ≤ z.state ∧ z.rest.length ≤ xs.length ∧ arm.valid (point w xs z)

theorem initial (arm : Templates.Facts .scan) : Numeric arm w xs (first w xs) := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,?_⟩
  simpa [point,first,Propagation.start] using arm.init xs.length

variable (ops : Operations p w locs .object m (Objects.active w locs m)) (P : Assertion)
  (link : Header.Linked library p)

theorem advance (arm : Templates.Facts .scan) (now : Numeric arm w xs z)
    (edge : (model ops P).Move z t) :
    Numeric arm w xs t ∧
      Propagation.rank (point w xs t) < Propagation.rank (point w xs z) := by
  obtain ⟨i,x,ys,j,rfl,rfl,_⟩ := shape ops P edge
  obtain ⟨lo,len,before⟩ := now
  change w.first ≤ i at lo
  change ys.length + 1 ≤ xs.length at len
  have stride : i-w.first = 1*(xs.length - (ys.length+1)) := (arm.read before).stride
  have go : Propagation.allowed (profile .scan) (point w xs ⟨i,x::ys,j⟩) .back := by
    change i-w.first < xs.length
    omega
  have step := arm.step before go
  have same : Propagation.move (profile .scan) (point w xs ⟨i,x::ys,j⟩) =
      point w xs ⟨i+1,ys,j+3+1⟩ := by
    change Propagation.Point.mk xs.length (i-w.first+1) (xs.length-(ys.length+1)+1) (j+4) =
      Propagation.Point.mk xs.length (i+1-w.first) (xs.length-ys.length) (j+3+1)
    rw [show i-w.first+1 = i+1-w.first by omega,
        show xs.length-(ys.length+1)+1 = xs.length-ys.length by omega]
  rw [same] at step
  exact ⟨⟨Nat.le.step lo,Nat.le_of_succ_le len,step.1⟩,step.2⟩

theorem terminal {a : Mark} (no : ((model ops P).turn a).flag = false) :
    ((model ops P).turn a).fee = fee a ∧
    (a.rest = [] ∨ ∃ ys, a.rest = w.key :: ys) := by
  rcases a with ⟨i,_|⟨x,ys⟩,j⟩
  · exact ⟨rfl,.inl rfl⟩
  by_cases hit : x = w.key
  · subst x
    exact ⟨by simp [JointLoop.Model.turn,model,JointLoop.Decision.fee,fee],.inr ⟨_,rfl⟩⟩
  · simp [JointLoop.Model.turn,model,hit,JointLoop.Decision.flag] at no

/-- The numerical back-edge account and physical last guard give different
components of the same total. Keep a positive remaining rank on a hit. -/
structure Report (w : Window D) (m : Memory) (xs : List Int) (z : Mark)
    (edits : List Atom) : Prop where
  progress : Propagation.rank (point w xs z) = z.rest.length
  paid : z.paid = 4 * (z.state - w.first)
  stop : z.rest = [] ∨ ∃ ys, z.rest = w.key :: ys
  last : (PhysicalSearch.table w m).cost z.state z.rest = some (fee z)
  total : spent edits = 4 * (z.state - w.first) + fee z

variable {arm : Templates.Facts .scan} {edits : List Atom}

theorem account (now : Numeric arm w xs z)
    (summary : Summary (PhysicalSearch.table w m) (model ops P) (first w xs) z edits)
    (stop : (model ops P).Stop γ (site link) z ((model ops P).store z) ((model ops P).tested z)) :
    Report w m xs z edits := by
  have stride : z.state - w.first = 1 * (xs.length-z.rest.length) := (arm.read now.2.2).stride
  have charge : z.paid = 4 * (xs.length-z.rest.length) := (arm.read now.2.2).slots
  have len := now.2.1
  have paid : z.paid = 4 * (z.state-w.first) := by omega
  obtain ⟨cost,shape⟩ := terminal ops P stop.seen.checked.1
  have billed : (model ops P).slots z = fee z :=
    ((model ops P).chargeStop stop.seen.checked.1).trans cost
  refine ⟨?_,paid,shape,?_,?_⟩
  · change xs.length - (z.state - w.first) = z.rest.length
    omega
  · rw [(PhysicalSearch.matchesPlan ops P).cost]
    exact congrArg some billed
  · have frame := summary.edits.frame.size
    rw [JointLoop.Model.tested,Method.padded_size,(model ops P).storeSize,
      (model ops P).storeSize,cost,paid] at frame
    simpa [first,Nat.add_assoc] using frame.symm

#print axioms advance
#print axioms terminal
#print axioms account
end Theseus.Tests.PhysicalScan
