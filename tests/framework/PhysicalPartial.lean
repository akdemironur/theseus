import tests.framework.PhysicalDrain
import tests.framework.partial.Model

/-! drain_until reuses the deletion projections of clear after an
effectful guard. The borrowed key might share storage with other
caller data. Only its proved separation from the list is used. -/
noncomputable section
namespace Theseus.Tests.PhysicalPartial
open Framework Framework.Physical Logic Logic.Indexed Library Library.IntList
open JointPartial
open PhysicalDrain (consume test testEdits consumeEdits)
open Iris
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {a : Addr} {key : Int} {n : Node}
  {xs ys : List Node} {j : Nat} {γ : GName}

def gen (m : Memory) (a : Addr) :=
  (m.blocks[a.block]?.join.map Block.generation).getD 0

def moreReads (m : Memory) (s : Site) := test m s ++ [.spend 1]

def compare (m : Memory) (s : Site) (a : Addr) (n : Node) : List Atom :=
  [.read a (gen m a)] ++ test m s ++ [.read n.data 0]

def table (m : Memory) (s : Site) (a : Addr) (key : Int) : Table (JointDrain.Store m) Node where
  rows u rest := match rest with
    | [] => [⟨moreReads u.val s,none⟩]
    | x::_ => [⟨moreReads u.val s ++ compare u.val s a x,
        if key = x.value then none else some (consume u.val s x,0)⟩]
  update u x rest _ := JointDrain.remove s u x rest

theorem matchesPlan : (table m s a key).Matches (model γ m s xs a key) := by
  intro q rest
  cases rest with
  | nil => rfl
  | cons x tail =>
    by_cases eq : key = x.value <;>
      simp only [Table.turn,table,JointLoop.Model.turn,model,eq,↓reduceIte] <;> rfl

theorem guard (h : Ready m s xs) :
    Edits (active m s a j) (Method.padded (active m s a j) 1) (moreReads m s) :=
  (testEdits (j := j) (arg := .ref keyId a) (show keyId ≠ "this" by decide) h).thenDo (.spend _ 1)

theorem comparison {b : Block} {g : Nat} (h : Ready m s (n::ys))
    (slot : Slot m a b g .int .live (.num key)) :
    Edits (active m s a j) (active m s a j) (compare m s a n) := by
  have frame := env (a := a) h j
  have generation : gen m a = g := by simp [gen,slot.present,slot.gen]
  unfold compare
  rw [generation]
  have read := Edits.read (frame.slot slot) (by simp)
  have checked := testEdits (j := j) (arg := .ref keyId a) (show keyId ≠ "this" by decide) h
  exact (read.thenDo checked).thenDo (.read (frame.slot h.first.data) (by simp))

theorem verified :
    Physical.Checked (table m s a key) (model γ m s xs a key) γ site := by
  refine ⟨laws,matchesPlan,?_,?_⟩
  · rintro ⟨u,ys,j⟩ live
    have ready : Ready u.val s ys := live.owns.1
    have run := guard (j := j) (a := a) ready
    rw [JointLoop.Model.tested,fee]
    cases ys with
    | nil => exact run
    | cons x tail =>
      obtain ⟨_,_,slot⟩ := live.owns.2.2
      have next := comparison (j := j+1) ready slot
      change Edits (Method.padded (active u.val s a j) 1)
        (Method.padded (active u.val s a j) 1) _ at next
      by_cases eq : key = x.value <;>
        simp only [Table.guard,table,eq,↓reduceIte] <;> exact run.thenDo next
  · intro z t live edge
    obtain ⟨u,n,ys,j,rfl,rfl,miss⟩ := JointPartial.shape edge
    have ready : Ready u.val s (n::ys) := live.owns.1
    rw [JointLoop.Model.tested,fee]
    simp only [Table.body,table,miss,↓reduceIte]
    exact consumeEdits (j := j+1) (arg := .ref keyId a) (show keyId ≠ "this" by decide) rfl ready

theorem cost (u : JointDrain.Store m) (ys : List Node) (s : Site) (a : Addr) (key : Int)
    (γ : GName) :
    (table m s a key).cost u ys = some (2*(consumed key ys).length+1) := by
  rw [(matchesPlan (γ := γ) (xs := ys)).cost,JointPartial.cost]

theorem paidStop (u : JointDrain.Store m) (s : Site) (a : Addr) (n : Node) (ys : List Node) :
    (table m s a n.value).cost u (n::ys) = some 1 := by
  rw [Table.cost]
  simp only [Table.turn,table,↓reduceIte]
  rfl

/-- Re-establish the borrowed slot using only the inferred write set.
Disjointness follows from the receiver and consumed head membership
laws, even when the caller holds aliases of the reference. -/
theorem keySurvives {z t : JointDrain.Mark m} {u v out : Memory}
    (edge : (model γ m s xs a key).plan.Advanced z u v t out) :
    (model γ m s xs a key).Joint γ site z u v t out ∧
    (Projection.cell a).Kept u out ∧
    (∀ b g, Slot u a b g .int .live (.num key) → ∃ b', Slot out a b' g .int .live (.num key)) := by
  obtain ⟨frame,joint,_⟩ := verified.advance edge
  have keep : (Projection.cell a).Kept u out := by
    obtain ⟨st,n,ys,j,rfl,rfl,miss⟩ := JointPartial.shape edge.change.1
    have away : ¬footprint s xs a.block := edge.holds.1.2
    have member : n ∈ xs := edge.holds.1.1 n List.mem_cons_self
    have outside : ¬n.owns a.block := fun own => away (.inr ⟨n,member,own⟩)
    have field : a ≠ s.field := by
      rintro rfl
      exact away (.inl s.ownsField)
    have no : a.block ≠ n.root ∧ a.block ≠ n.data.block ∧ a.block ≠ n.next.block := by
      simp only [Node.owns,Node.data,Node.next] at outside ⊢
      omega
    apply frame.protect
    simp only [Table.guard,Table.body,table,miss,↓reduceIte]
    change (Projection.cell a).blocked ((moreReads st.val s ++ compare st.val s a n) ++
      consume st.val s n) = false
    simp [Projection.blocked,writes,released,moreReads,test,consume,compare,
      PhysicalDrain.dropHead,field,no.1,no.2.1,no.2.2]
  exact ⟨joint,keep,fun _ _ slot => keep slot⟩

end Theseus.Tests.PhysicalPartial
