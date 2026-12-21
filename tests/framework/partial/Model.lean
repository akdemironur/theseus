import tests.framework.partial.Local

/-! The public answer is a suffix of the original list of identified nodes.
    The key is borrowed through a reference outside the list footprint.
    The loop owns no additional key ticket. -/
noncomputable section
namespace Theseus.Tests.JointPartial
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList Applications.Nodes Iris
open JointDrain (Store Mark remove first)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {m : Memory} {s : Site} {a : Addr} {xs ys : List Node} {n : Node}
  {j g : Nat} {b : Block} {key : Int} {γ : GName}

def consumed (key : Int) : List Node → List Node
  | [] => []
  | n::ys => if key = n.value then [] else n :: consumed key ys

def suffix (key : Int) : List Node → List Node
  | [] => []
  | n::ys => if key = n.value then n::ys else suffix key ys

theorem partition (key : Int) (xs : List Node) : xs = consumed key xs ++ suffix key xs := by
  induction xs with
  | nil => rfl
  | cons n ys ih =>
    by_cases eq : key = n.value
    · simp [consumed,suffix,eq]
    · simpa only [consumed,suffix,ite_eq_right eq,List.cons_append,List.cons.injEq,true_and] using ih

def model (γ : GName) (m : Memory) (s : Site) (xs : List Node) (a : Addr) (key : Int) :
    JointLoop.Model (Store m) Node (List Node) where
  empty _ := 1
  decide u n ys := if key = n.value then .stop 1 else .advance 1 1 (remove s u n ys)
  value _ ys := suffix key ys
  inv z := (∀ n ∈ z.rest, n ∈ xs) ∧ ¬footprint s xs a.block
  ready u ys := Ready u.val s ys ∧ Guarded u.val ∧ ∃ b g, Slot u.val a b g .int .live (.num key)
  own _ ys := representation γ s ys
  writes := footprint s xs
  retires := Node.owns
  base u := u.val
  activation u := Method.body cls s.loc (.ref keyId a) u.val
  extent := m.blocks.size
  width := 1
  baseSize u := u.property
  localSize u := by simp only [Method.body,enter_size,frame_size,u.property,Method.Arg.cost]
  prior u _ lt := Method.prior (cls := cls) (a := s.loc) (arg := .ref keyId a) (m := u.val)
    (by rw [u.property]; exact lt)

theorem cost (γ : GName) (s : Site) (xs : List Node) (a : Addr) (key : Int)
    (u : Store m) (ys : List Node) :
    (model γ m s xs a key).cost u ys = 2*(consumed key ys).length + 1 := by
  induction ys generalizing u with
  | nil => rfl
  | cons n ys ih =>
    rw [JointLoop.Model.cost,consumed]
    by_cases eq : key = n.value
    · simp only [model,eq,ite_true]
      rfl
    · simp only [model,ite_eq_right eq,List.length_cons]
      erw [ih]
      omega

theorem shape {z t : Mark m} (move : (model γ m s xs a key).Move z t) :
    ∃ u n ys j, z = ⟨u,n::ys,j⟩ ∧ t = ⟨remove s u n ys,ys,j+1+1⟩ ∧ key ≠ n.value := by
  cases move with
  | @step u r n ys j g b selected =>
    change (if key = n.value then JointLoop.Decision.stop 1 else .advance 1 1 (remove s u n ys)) =
      .advance g b r at selected
    split at selected
    · cases selected
    · cases selected
      exact ⟨_,_,_,_,rfl,rfl,by assumption⟩

theorem flag (z : Mark m) :
    ((model γ m s xs a key).turn z).flag = keepGoing key z.rest := by
  rcases z with ⟨u,_|⟨n,ys⟩,j⟩
  · rfl
  · by_cases eq : key = n.value <;>
      simp [JointLoop.Model.turn,model,eq,JointLoop.Decision.flag,keepGoing]

theorem fee (z : Mark m) : ((model γ m s xs a key).turn z).fee = 1 := by
  rcases z with ⟨u,_|⟨n,ys⟩,j⟩
  · rfl
  · by_cases eq : key = n.value <;> simp [JointLoop.Model.turn,model,eq,JointLoop.Decision.fee]

theorem laws : (model γ m s xs a key).Laws γ site := by
  constructor
  · intro z live
    exact (show Ready z.state.val s z.rest from live.owns.1).runtime
  · intro z live x mem i own
    have ready : Ready z.state.val s z.rest := live.owns.1
    have node := ready.layout.nodes x mem
    have split : i = x.root ∨ i = x.data.block ∨ i = x.next.block := by
      change x.owns i at own
      simp only [Node.owns,Node.data,Node.next] at *
      omega
    rcases split with rfl|rfl|rfl
    · exact ⟨_,node.header⟩
    · obtain ⟨_,eq⟩ := node.data
      exact ⟨_,eq⟩
    · obtain ⟨_,eq⟩ := node.next
      exact ⟨_,eq⟩
  · rintro ⟨u,ys,j⟩ live
    have room : (active u.val s a j).blocks.size +
        (model γ m s xs a key).cost u ys ≤ 2^31 := live.room
    rw [cost] at room
    rw [JointLoop.Model.tested,flag,fee]
    obtain ⟨_,_,slot⟩ := live.owns.2.2
    exact guardPath (m := u.val) (j := j) live.owns.1 live.owns.2.1 slot (by omega)
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,ne⟩ := shape move
    have room : (active u.val s a j).blocks.size +
        (model γ m s xs a key).cost u (n::ys) ≤ 2^31 := live.room
    rw [cost,consumed,ite_eq_right ne,List.length_cons] at room
    rw [JointLoop.Model.tested,fee,JointLoop.Model.store,Method.padded_add]
    have room' : (active u.val s a (j+1)).blocks.size < 2^31 := by
      simp only [active,enter_size,padded_size] at *
      omega
    exact fun k vs _ => bodyPath (n := n) (xs := ys) live.owns.1 room' k vs
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := shape move
    exact ⟨fun x hx => live.holds.1.1 x (.tail _ hx), live.holds.1.2⟩
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := shape move
    have h : Ready u.val s (n::ys) := live.owns.1
    obtain ⟨b,g,slot⟩ := live.owns.2.2
    have away : ¬footprint s (n::ys) a.block := by
      rintro (hs|⟨x,hx,own⟩)
      · exact live.holds.1.2 (.inl hs)
      · exact live.holds.1.2 (.inr ⟨x,live.holds.1.1 x hx,own⟩)
    exact ⟨h.detach,h.detach_guard live.owns.2.1,
      b,g,slot.transport (JointDrain.unchanged away) h.detach.runtime⟩
  · intro z t _ move
    obtain ⟨u,n,ys,j,rfl,rfl,ne⟩ := shape move
    change suffix key ys = suffix key (n::ys)
    rw [suffix,ite_eq_right ne]
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl,_⟩ := shape move
    have change := JointDrain.exchange (u := u) (n := n) (ys := ys) (s := s) (phase := .live)
      (xs := xs) (j := j) (γ := γ) live.owns.1 live.holds.1.1
    exact ⟨change.scopes,change.update,change.gone,change.staysDead,change.kept,change.outside⟩

theorem start (h : Ready m s xs) (guard : Guarded m) (apart : ¬footprint s xs a.block)
    (slot : Slot m a b g .int .live (.num key))
    (room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31) :
    (model γ m s xs a key).Live (first m xs) := by
  refine ⟨⟨⟨fun _ hx => hx,apart⟩,rfl⟩,⟨h,guard,b,g,slot⟩,?_⟩
  change (active m s a 0).blocks.size + (model γ m s xs a key).cost ⟨m,rfl⟩ xs ≤ 2^31
  rw [cost]
  simp only [active,enter_size,padded_size,frame_size,Method.Arg.cost]
  omega

end Theseus.Tests.JointPartial
