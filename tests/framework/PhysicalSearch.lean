import Theseus.Framework.Physical
import tests.framework.JointLoop

/-! Derive projections of the actual object-mode iterator activation.
The key comes from the imported field binding. A short-circuit stop
does not require a live element beyond the search range. -/
noncomputable section
namespace Theseus.Tests.PhysicalSearch
open Framework Framework.Physical Logic Logic.Indexed Library Library.Search
open Applications.Seek JointSearch Iris
local bi (IProp CppGF)

variable {p : Program} {w : Window D} {m : Memory} {γ : GName}
  {i j : Nat} {x : Int} {xs : List Int}

def left (w : Window D) (m : Memory) := (Objects.left w locs m).cursor
def right (w : Window D) (m : Memory) (i : Nat) := (Objects.right w locs m i).cursor

def key (w : Window D) (m : Memory) :=
  let header := m.blocks[w.range.block]?.join
  let field := header.bind (fun b => b.fields.find? (·.id == D.keyField))
  (field.bind Member.binding).getD Addr.null

def generation (m : Memory) (a : Addr) :=
  (m.blocks[a.block]?.join.map Block.generation).getD 0

def comparison (w : Window D) (m : Memory) (i : Nat) : List Atom :=
  [.read (left w m).field (left w m).generation,
   .read (right w m i).field (right w m i).generation,.spend 2]

def current (w : Window D) (m : Memory) (i : Nat) : List Atom :=
  [.read (left w m).field (left w m).generation,.spend 1,
   .read (w.owner.addr i) w.owner.generation,.read (key w m) (generation m (key w m))]

def increment (w : Window D) (m : Memory) : List Atom :=
  [.read (left w m).field (left w m).generation,
   .write (left w m).field (left w m).generation,.spend 1]

def table (w : Window D) (m : Memory) : Table Nat Int where
  rows i ys := match ys with
    | [] => [⟨comparison w m i,none⟩]
    | y::_ => [⟨comparison w m i ++ current w m i,
        if y = w.key then none else some (increment w m,0)⟩]
  update i _ _ _ := i+1

theorem keyLoaded (data : Inputs w m) :
    ∃ b, Slot m (key w m) b (generation m (key w m)) D.elem .live (.num w.key) := by
  obtain ⟨root,direct,_,_,_,member⟩ := data.record
  obtain ⟨f,a,b,g,found,eq,slot⟩ := member
  have address : key w m = a := by simp [key,direct.present,found,eq]
  rw [address]
  have gen : generation m a = g := by simp [generation,slot.present,slot.gen]
  rw [gen]
  exact ⟨b,slot⟩

abbrev loc (w : Window D) (m : Memory) (i j : Nat) := Objects.localAt w locs m i j

theorem cmp (data : Inputs w m) :
    Edits (loc w m i j) (Method.padded (loc w m i j) 2) (comparison w m i) := by
  have lhs := (Objects.lhs (n := locs) (i := i) (count := j) data).pointer
  have rhs := (Objects.rhs (n := locs) (i := i) (count := j) data).pointer
  exact (Edits.read lhs (by simp)).thenDo
    ((Edits.read rhs (by simp)).thenDo (.spend _ 2))

theorem element (data : Suffix w m i (x::xs)) :
    Edits (loc w m i j) (Method.padded (loc w m i j) 1) (current w m i) := by
  have lhs := (Objects.lhs (n := locs) (i := i) (count := j) data.toInputs).pointer
  obtain ⟨_,k⟩ := keyLoaded data.toInputs
  obtain ⟨_,a⟩ := data.head
  have extend {addr b g ty v} (slot : Slot m addr b g ty .live v) :
      Slot (Method.padded (loc w m i j) 1) addr b g ty .live v :=
    Method.slot_pad (Method.slot_pad (slot.transport
      (Objects.prior (Array.getElem?_eq_some_iff.mp slot.present).choose) slot.runtime))
  exact (Edits.read lhs (by simp)).thenDo ((Edits.spend _ 1).thenDo
    ((Edits.read (extend a) (by simp)).thenDo (.read (extend k) (by simp))))

theorem move (data : Inputs w m) :
    Edits (loc w m i j) (loc w m (i+1) (j+1)) (increment w m) := by
  have lhs := (Objects.lhs (n := locs) (i := i) (count := j) data).pointer
  have write := Edits.write (w := .ptr (w.owner.addr (i+1))) lhs True.intro
  have path := (Edits.read lhs (by simp)).thenDo (write.thenDo (.spend _ 1))
  rw [Objects.updated data,Method.padded_add] at path
  exact path

variable (ops : Operations p w locs .object m (Objects.active w locs m)) (P : Assertion)

theorem matchesPlan : (table w m).Matches (model ops P) := by
  intro i ys
  cases ys with
  | nil => rfl
  | cons y ys =>
    by_cases hit : y = w.key
    · subst y
      simp only [Table.turn,table,JointLoop.Model.turn,model,↓reduceIte]
      rfl
    · simp only [Table.turn,table,JointLoop.Model.turn,model,hit,↓reduceIte]
      rfl

theorem verified (link : Header.Linked library p) :
    Physical.Checked (table w m) (model ops P) γ (site link) := by
  refine ⟨laws ops P link,matchesPlan ops P,?_,?_⟩
  · rintro ⟨i,ys,j⟩ live
    have data : Suffix w m i ys := live.owns
    have run := cmp (i := i) (j := j) data.toInputs
    cases ys with
    | nil => exact run
    | cons y ys =>
      have next := element (j := j+2) data
      rw [show loc w m i (j+2) = Method.padded (loc w m i j) 2 from Method.padded_add.symm] at next
      have both := run.thenDo next
      rw [Method.padded_add] at both
      by_cases hit : y = w.key
      · subst y
        simp only [Table.guard,table,JointLoop.Model.tested,JointLoop.Model.turn,model,↓reduceIte]
        exact both
      · simp only [Table.guard,table,JointLoop.Model.tested,JointLoop.Model.turn,model,hit,↓reduceIte]
        exact both
  · intro z t live edge
    obtain ⟨i,y,ys,j,rfl,rfl,miss⟩ := shape ops P edge
    have data : Suffix w m i (y::ys) := live.owns
    have run := move (i := i) (j := j+3) data.toInputs
    rw [show loc w m i (j+3) = Method.padded (loc w m i j) 3 from Method.padded_add.symm] at run
    simp only [Table.body,table,JointLoop.Model.tested,JointLoop.Model.turn,model,miss,↓reduceIte]
    exact run

/-- A hit still reads the element. The short-circuit branch pays only
for comparison. Both stop costs are predicted without an output store. -/
theorem costs (w : Window D) (m : Memory) (i : Nat) (xs : List Int) :
    (table w m).cost i [] = some 2 ∧
    (table w m).cost i (w.key::xs) = some 3 ∧
    (table w m).cost i [w.key+1] = some 6 := by
  refine ⟨rfl,?_,?_⟩
  · rw [Table.cost]
    simp only [Table.turn,table,↓reduceIte]
    rfl
  · rw [Table.cost]
    simp only [Table.turn,table,show w.key + 1 ≠ w.key by omega,↓reduceIte]
    rfl

theorem nonempty (link : Header.Linked library p)
    (start : (model ops P).Live ⟨i,w.key::xs,j⟩) :
    let z : Mark := ⟨i,w.key::xs,j⟩
    let D := model ops P
    Frame (D.store z) (D.tested z) ((table w m).guard z) ∧
      D.Stop γ (site link) z (D.store z) (D.tested z) ∧
      (table w m).cost i (w.key::xs) = some ((D.tested z).blocks.size - (D.store z).blocks.size) := by
  intro z D
  have no : (D.turn z).flag = false := by
    simp [D,z,model,JointLoop.Model.turn,JointLoop.Decision.flag]
  exact (verified ops P link).stop ⟨start,no,rfl⟩

/-- The net write set of a continuing iteration comes from put. The
three other local blocks and every old block are covered by the same
projection law as any caller alias outside the changed field. -/
theorem advance (link : Header.Linked library p) {z t : Mark} {u v out : Memory}
    (edge : (model ops P).plan.Advanced z u v t out) :
    (model ops P).Joint γ (site link) z u v t out ∧
    (table w m).cost z.state z.rest = some ((model ops P).slots z) ∧
    ((table w m).cost t.state t.rest).map (out.blocks.size + ·) =
      ((table w m).cost z.state z.rest).map (u.blocks.size + ·) ∧
    (∀ j, j < u.blocks.size → j ≠ (left w m).field.block → out.blocks[j]? = u.blocks[j]?) ∧
    (∀ a, a ≠ (left w m).field → (Projection.cell a).Kept u out) := by
  obtain ⟨frame,both,balance⟩ := (verified (γ := γ) ops P link).advance edge
  refine ⟨both,(matchesPlan ops P).cost _ _,balance,?_⟩
  obtain ⟨i,y,ys,j,rfl,rfl,miss⟩ := shape ops P edge.change.1
  have edits : (table w m).guard ⟨i,y::ys,j⟩ ++ (table w m).body ⟨i,y::ys,j⟩ =
      comparison w m i ++ current w m i ++ increment w m := by
    simp only [Table.guard,Table.body,table,miss,↓reduceIte]
    rfl
  rw [edits] at frame
  constructor
  · intro k lt ne
    apply frame.protect (.block k) _ lt
    simp [Projection.blocked,affected,writes,released,comparison,current,increment,ne]
  · intro a ne
    apply frame.protect
    simp [Projection.blocked,writes,released,comparison,current,increment,ne]

theorem imported (γ : GName) (link : Header.Linked library p) (inputs : Inputs w m)
    (room : m.blocks.size + 4 ≤ 2^31) (xs : List Int) :
    let checked := originalAt (instantiated link .int4)
    let localOps := Objects.dictionary checked Selection.int4.layout inputs
      (checked.shape.locals .object) room
    Physical.Checked (table w m) (model localOps (values γ w w.first xs)) γ (site link) :=
  verified _ _ link

end Theseus.Tests.PhysicalSearch
