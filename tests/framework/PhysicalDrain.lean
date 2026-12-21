import Theseus.Framework.Physical
import tests.framework.JointDrain

/-! The root, data and next member are three released blocks. The
receiver field is a write. The unchanged receiver header and the
method receiver local are inferred separately from that footprint. -/
noncomputable section
namespace Theseus.Tests.PhysicalDrain
open Framework Framework.Physical Logic Logic.Indexed Library Library.IntList
open Applications Applications.Nodes Iris
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {s : Site} {n : Node} {phase : Phase}
  {xs ys : List Node} {j : Nat} {γ : GName}

def test (m : Memory) (s : Site) : List Atom :=
  [.read (PointerLocal.addr m) 0,.read s.field 0]

def dropHead (n : Node) : List Atom :=
  [.release n.root,.release n.data.block,.release n.next.block]

def consume (m : Memory) (s : Site) (n : Node) : List Atom :=
  test m s ++ [.read n.next 0,.write s.field 0] ++ dropHead n ++ [.spend 1]

def table (m : Memory) (s : Site) : Table (JointDrain.Store m) Node where
  rows u rest := match rest with
    | [] => [⟨test u.val s,none⟩]
    | x::_ => [⟨test u.val s,some (consume u.val s x,0)⟩]
  update u x rest _ := JointDrain.remove s u x rest

theorem matchesPlan : (table m s).Matches (JointDrain.model γ m s xs phase) := by
  intro q rest
  cases rest <;> rfl

theorem remove {tail : Addr} (h : NodeAt m n tail) :
    Edits m (IntList.erase m n) (dropHead n) := by
  have data : (Physical.erase m n.root).blocks[n.data.block]? =
      some (some (n.payload (.num n.value))) := by
    simpa [Physical.erase,Node.data] using h.data.present
  have next : (Physical.erase (Physical.erase m n.root) n.data.block).blocks[n.next.block]? =
      some (some (n.link (.ptr tail))) := by
    simpa [Physical.erase,Node.data,Node.next] using h.next.present
  exact (Edits.release h.header).thenDo ((Edits.release data).thenDo (.release next))

/-- The clear loop and the variant with a borrowed key have the same
store edits. Only their method frames differ. -/
def stage (m : Memory) (s : Site) (j : Nat) (arg : Method.Arg) :=
  (Method.padded (Method.frame cls s.loc arg m) j).enter

variable {arg : Method.Arg}

theorem environment (h : Ready m s xs phase) (distinct : arg.distinct) :
    Environment m (stage m s j arg) s :=
  ((Environment.frame h distinct).pad j).enter

theorem testEdits (distinct : arg.distinct) (h : Ready m s xs phase) :
    Edits (stage m s j arg) (stage m s j arg) (test m s) := by
  have active := environment (j := j) h distinct
  exact (Edits.read active.self (by simp)).thenDo (.read (active.slot h.field) (by simp))

theorem writeHead (distinct : arg.distinct) (h : Ready m s (n::ys) phase) :
    Edits (stage m s j arg) (stage (IntList.advance m s n ys) s j arg)
      [.read n.next 0,.write s.field 0] := by
  have frame := environment (j := j) h distinct
  have write := Edits.write (w := .ptr (top ys)) (frame.slot h.headSlot) True.intro
  have run := (Edits.read (frame.slot h.first.next) (by simp)).thenDo write
  unfold stage at run
  rw [put_enter,put_pad ((Environment.frame h distinct).slot h.headSlot),
    put_frame h.headSlot] at run
  exact run

theorem drop (distinct : arg.distinct) (one : arg.cost = 1) (h : Ready m s (n::ys) phase) :
    Edits (stage (IntList.advance m s n ys) s j arg) (stage (detach m s n ys) s j arg)
      (dropHead n) := by
  have frame := environment (j := j) h.advance distinct
  have bound := h.held.layout.bound
  have here := h.held.transport (out := stage (IntList.advance m s n ys) s j arg)
    (fun _ own => frame.prior _ (Nat.lt_of_le_of_lt own.2 bound)) frame.self.runtime
  have run := remove here
  unfold stage at run
  rw [erase_enter,erase_pad (by rw [frame_size]; omega),erase_frame bound one] at run
  exact run

theorem consumeEdits (distinct : arg.distinct) (one : arg.cost = 1) (h : Ready m s (n::ys) phase) :
    Edits (stage m s j arg) (stage (detach m s n ys) s (j+1) arg) (consume m s n) := by
  have actions := ((testEdits (j := j) distinct h).thenDo (writeHead distinct h)).thenDo (drop distinct one h)
  exact actions.thenDo (.spend _ 1)

theorem verified (link : Header.Linked library p) (ok : phase = .live ∨ phase = .destroying) :
    Physical.Checked (table m s) (JointDrain.model γ m s xs phase) γ (JointDrain.site link) := by
  refine ⟨JointDrain.laws link ok,matchesPlan,?_,?_⟩
  · rintro ⟨u,ys,j⟩ live
    have ready : Ready u.val s ys phase := live.owns.1
    cases ys <;> exact testEdits (arg := .none) trivial ready
  · intro z t live edge
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := JointDrain.shape edge
    exact consumeEdits (arg := .none) trivial rfl (show Ready u.val s (n::ys) phase from live.owns.1)

theorem finalTest (link : Header.Linked library p) (ok : phase = .live ∨ phase = .destroying)
    {z : JointDrain.Mark m} {u v : Memory}
    (seen : (JointDrain.model γ m s xs phase).plan.Seen z u false v) :
    (JointDrain.model γ m s xs phase).Stop γ (JointDrain.site link) z u v ∧
      (table m s).cost z.state z.rest = some 0 ∧ u = v := by
  have stop := (verified link ok).stop seen
  have exhausted := JointDrain.exhausted seen.checked.1
  refine ⟨stop.2.1,?_,?_⟩
  · rw [exhausted]; rfl
  · rw [show u = (JointDrain.model γ m s xs phase).store z from seen.holds.2,
      show v = (JointDrain.model γ m s xs phase).tested z from seen.checked.2]
    simp only [JointLoop.Model.tested,JointLoop.Model.turn,exhausted]
    rfl

theorem advance (link : Header.Linked library p) (ok : phase = .live ∨ phase = .destroying)
    {z t : JointDrain.Mark m} {u v out : Memory}
    (edge : (JointDrain.model γ m s xs phase).plan.Advanced z u v t out) :
    (JointDrain.model γ m s xs phase).Joint γ (JointDrain.site link) z u v t out ∧
    ((table m s).cost t.state t.rest).map (out.blocks.size + ·) =
      ((table m s).cost z.state z.rest).map (u.blocks.size + ·) ∧
    (∀ j, m.blocks.size ≤ j → j < u.blocks.size → out.blocks[j]? = u.blocks[j]?) ∧
    out.blocks[s.root]? = u.blocks[s.root]? ∧
    (∀ n, z.rest = n::t.rest → ∀ j, n.owns j → out.blocks[j]? = some none) := by
  obtain ⟨frame,both,balance⟩ := (verified link ok).advance edge
  refine ⟨both,balance,?_⟩
  obtain ⟨st,n,ys,j,rfl,rfl⟩ := JointDrain.shape edge.change.1
  have live : Ready st.val s (n::ys) phase := edge.owns.1
  change Frame u out (test st.val s ++ consume st.val s n) at frame
  have away (l : Nat) (outside : l ≠ s.field.block) (old : ¬n.owns l) (lt : l < u.blocks.size) :
      out.blocks[l]? = u.blocks[l]? := by
    apply frame.protect (.block l) _ lt
    have parts : l ≠ n.root ∧ l ≠ n.data.block ∧ l ≠ n.next.block := by
      simp only [Node.data,Node.next,Node.owns] at *
      omega
    simp [Projection.blocked,affected,writes,released,test,consume,dropHead,outside,
      parts.1,parts.2.1,parts.2.2]
  have bound := live.first.layout.bound
  have head := live.layout.bound
  have width := st.property
  refine ⟨?_,?_,?_⟩
  · intro l lo lt
    exact away _ (by simp only [Site.field]; omega) (by unfold Node.owns; omega) lt
  · have distinct : ¬n.owns s.root := fun hit =>
      live.disjoint hit (.inl ⟨Nat.le_refl _,Nat.le_add_right ..⟩)
    have size : u.blocks.size = m.blocks.size + 1 + j :=
      (congrArg (fun x : Memory => x.blocks.size) edge.holds.2).trans
        ((JointDrain.model γ m s xs phase).storeSize _)
    exact away s.root (by simp [Site.field]) distinct (by omega)
  · intro x eq l owned
    have same : n = x := (List.cons.inj eq).1
    subst x
    apply frame.gone
    simp [test,consume,dropHead,released,Node.data,Node.next]
    unfold Node.owns at owned
    omega

end Theseus.Tests.PhysicalDrain
