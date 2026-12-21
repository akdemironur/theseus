import Theseus.Framework.PropagationProof
import Theseus.Framework.PhysicalWalk
import tests.framework.PhysicalPartial

/-! Constrained inference for drain_until. Only the back-edge profile
belongs to the numeric generator. The last guard spends one slot on
either alternative, as determined by the physical table. -/
namespace Theseus.Tests.OwnedProgress
open Framework Framework.Propagation Logic Logic.Indexed Library Library.IntList
open JointPartial Iris
open JointDrain (Mark Store first remove)
open PhysicalPartial (table)

def origin : Occurrence := ⟨``drainDecl,[0,0]⟩

theorem location : (Occurrence.Node.stmt drainDecl.fn.body).atPath origin.path =
    some (.stmt position.statement) := rfl

def profile : Profile := ⟨1,2,true⟩
def proposal := (propose profile .constrained).getD ⟨.finite 0,[]⟩
theorem success : infer profile .constrained = .ok proposal := rfl
theorem certificate : Verified profile proposal := accepted success

variable {m : Memory} {s : Site} {a : Addr} {key : Int} {xs : List Node}
  {γ : GName} {z t : Mark m}

/-- Distance is measured from paid slots. The independent ghost tick
uses the actual remaining nodes, including the entire retained suffix. -/
def point (xs : List Node) (z : Mark m) : Point :=
  ⟨xs.length,z.paid / 2,xs.length - z.rest.length,z.paid⟩

def Numeric (xs : List Node) (z : Mark m) :=
  z.rest.length ≤ xs.length ∧ holds proposal.facts (point xs z)

theorem initial : Numeric xs (first m xs) := by
  refine ⟨Nat.le_refl _,?_⟩
  simpa only [point,first,Nat.sub_self,Propagation.start] using certificate.init xs.length

theorem advance (now : Numeric xs z) (edge : (model γ m s xs a key).Move z t) :
    Numeric xs t ∧ rank (point xs t) < rank (point xs z) := by
  obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := JointPartial.shape edge
  obtain ⟨len,before⟩ := now
  change ys.length + 1 ≤ xs.length at len
  have stride : j/2 = 1*(xs.length - (ys.length+1)) := (certificate.read before).stride
  have go : allowed profile (point xs (m := m) ⟨u,n::ys,j⟩) .back := by
    change j/2 < xs.length
    omega
  have step := certificate.step before go
  have same : move profile (point xs (m := m) ⟨u,n::ys,j⟩) =
      point xs ⟨remove s u n ys,ys,j+1+1⟩ := by
    change Point.mk xs.length (j/2+1) (xs.length-(ys.length+1)+1) (j+2) =
      Point.mk xs.length ((j+1+1)/2) (xs.length-ys.length) (j+1+1)
    rw [show j/2+1 = (j+1+1)/2 by omega,
        show xs.length-(ys.length+1)+1 = xs.length-ys.length by omega]
  rw [same] at step
  exact ⟨⟨Nat.le_of_succ_le len,step.1⟩,step.2⟩

/-- Compile capacity from the actual guarded rows. Thread an arbitrary
valid prefix through the remaining table. The numeric projection supplies
its payment at each possible terminal, including early success. -/
theorem balance (u : Store m) (s : Site) (a : Addr) (key : Int) (ys : List Node)
    (v : Point) (valid : holds proposal.facts v) (room : v.x + ys.length = v.size) :
    ((table m s a key).cost u ys).map (v.paid + ·) =
      some (2 * (v.tick + (consumed key ys).length) + 1) := by
  induction ys generalizing u v with
  | nil =>
    have paid : v.paid = 2*v.tick := (certificate.read valid).slots
    change some (v.paid + 1) = some (2*(v.tick + 0)+1)
    exact congrArg (fun j => some (j+1)) paid
  | cons n ys ih =>
    rw [Physical.Table.cost,consumed]
    by_cases hit : key = n.value
    · simp only [Physical.Table.turn,table,hit,ite_true]
      have paid : v.paid = 2*v.tick := (certificate.read valid).slots
      change some (v.paid + 1) = some (2*(v.tick + 0)+1)
      exact congrArg (fun j => some (j+1)) paid
    · have go : allowed profile v .back := by
        change v.x < v.size
        rw [List.length_cons] at room
        omega
      have next := ih (remove s u n ys) (move profile v) (certificate.step valid go).1
        (by change v.x+1+ys.length = v.size; rw [List.length_cons] at room; omega)
      simp only [Physical.Table.turn,table,ite_eq_right hit]
      change (((table m s a key).cost (remove s u n ys) ys).map (2+·)).map (v.paid+·) =
        some (2*(v.tick+((consumed key ys).length+1))+1)
      rw [Option.map_map,show (v.paid+·) ∘ (2+·) = ((move profile v).paid+·) from
        funext (fun i => (Nat.add_assoc v.paid 2 i).symm),next]
      change some (2*(v.tick+1+(consumed key ys).length)+1) = _
      rw [show v.tick+1+(consumed key ys).length = v.tick+((consumed key ys).length+1) by omega]

theorem capacity (u : Store m) (s : Site) (a : Addr) (key : Int) (ys : List Node) :
    (table m s a key).cost u ys = some (2*(consumed key ys).length+1) := by
  simpa [Propagation.start] using
    balance u s a key ys _ (certificate.init ys.length) (Nat.zero_add _)

theorem live {b : Block} {g : Nat} (h : Ready m s xs) (guard : Guarded m)
    (apart : ¬footprint s xs a.block) (slot : Slot m a b g .int .live (.num key))
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    (model γ m s xs a key).Live (first m xs) := by
  let D := model γ m s xs a key
  have ok : (table m s a key).Matches D := PhysicalPartial.matchesPlan
  have slots := Option.some.inj ((ok.cost ⟨m,rfl⟩ xs).symm.trans (capacity _ _ _ _ _))
  refine ⟨⟨⟨fun _ hx => hx,apart⟩,rfl⟩,⟨h,guard,b,g,slot⟩,?_⟩
  change (D.store (first m xs)).blocks.size + D.cost ⟨m,rfl⟩ xs ≤ 2^31
  rw [slots,D.storeSize]
  change m.blocks.size+1+0+(2*(consumed key xs).length+1) ≤ 2^31
  omega

#print axioms location
#print axioms success
#print axioms certificate
#print axioms initial
#print axioms advance
#print axioms balance
#print axioms capacity
#print axioms live
end Theseus.Tests.OwnedProgress
