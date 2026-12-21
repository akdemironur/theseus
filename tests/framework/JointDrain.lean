import Theseus.Framework.JointLoop
import Theseus.Framework.Projection
import Theseus.Framework.Spatial
import Theseus.Framework.SelectionMode
import Theseus.Applications.ChainLaw
import Theseus.Library.IntList.Library

/-! The public IntList.clear loop. The same local deletion proof supplies
    both phases and all suffixes. The public invocation runs in live phase
    under its ordinary caller. -/
noncomputable section
namespace Theseus.Tests.JointDrain
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open Applications.Nodes Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def clearDecl := cpp_select% (definition library clearName)
def position := cpp_select% (loopSite clearDecl 0)
def condition := cpp_select% (Part.test position.statement)
def iteration := cpp_select% (Part.statement position.statement 0)

variable {p : Program} {m : Memory} {s : Site} {xs ys : List Node}
  {phase : Phase} {γ : GName} {k : Code} {vs : Stack}

def site (link : Header.Linked library p) : JointLoop.Site p :=
  ⟨clearDecl.link link,position.link link,condition,iteration,rfl⟩

abbrev Store (m : Memory) := {u : Memory // u.blocks.size = m.blocks.size}
abbrev Mark (m : Memory) := JointLoop.Cursor (Store m) Node

def remove (s : Site) (u : Store m) (n : Node) (ys : List Node) : Store m :=
  ⟨detach u.val s n ys,detach.size.trans u.property⟩

def first (m : Memory) (xs : List Node) : Mark m := ⟨⟨m,rfl⟩,xs,0⟩

def model (γ : GName) (m : Memory) (s : Site) (xs : List Node) (phase : Phase) :
    JointLoop.Model (Store m) Node Memory where
  empty _ := 0
  decide u n ys := .advance 0 1 (remove s u n ys)
  value u ys := drain u.val s ys
  inv z := z.paid + z.rest.length = xs.length ∧
    drain z.state.val s z.rest = drain m s xs ∧ ∀ n ∈ z.rest, n ∈ xs
  ready u ys := Ready u.val s ys phase ∧ Guarded u.val
  own _ ys := representation γ s ys
  writes := footprint s xs
  retires := Node.owns
  base u := u.val
  activation u := Method.body cls s.loc .none u.val
  extent := m.blocks.size
  width := 1
  baseSize u := u.property
  localSize u := by simp only [Method.body,enter_size,frame_size,u.property,Method.Arg.cost]
  prior u _ lt := Method.prior (cls := cls) (a := s.loc) (arg := .none) (m := u.val)
    (by rw [u.property]; exact lt)

theorem cost (γ : GName) (s : Site) (xs : List Node) (phase : Phase) (u : Store m) (ys : List Node) :
    (model γ m s xs phase).cost u ys = ys.length := by
  induction ys generalizing u with
  | nil => rfl
  | cons n ys ih =>
    rw [JointLoop.Model.cost]
    change 0 + 1 + (model γ m s xs phase).cost (remove s u n ys) ys = (n::ys).length
    rw [ih,List.length_cons]
    omega

theorem shape {z t : Mark m} (move : (model γ m s xs phase).Move z t) :
    ∃ u n ys j, z = ⟨u,n::ys,j⟩ ∧ t = ⟨remove s u n ys,ys,j+1⟩ := by
  cases move with
  | @step u r n ys j g b selected =>
    change JointLoop.Decision.advance 0 1 (remove s u n ys) = .advance g b r at selected
    cases selected
    exact ⟨_,_,_,_,rfl,rfl⟩

theorem unchanged {u : Memory} {n : Node} {j : Nat} (away : ¬footprint s (n::ys) j) :
    (detach u s n ys).blocks[j]? = u.blocks[j]? :=
  detach.same (by rintro rfl; exact away (.inl s.ownsField))
    (fun own => away (.inr (inside_cons.mpr (.inl own))))

/-- Presence follows from the receiver header and node layouts even
    while the receiver is being destroyed. -/
private theorem presentAt {i : Nat} (ready : Ready m s xs phase)
    (mem : footprint s xs i) : ∃ b, m.blocks[i]? = some (some b) := by
  rcases mem with site | ⟨n,hx,own⟩
  · have split : i = s.root ∨ i = s.field.block := by
      simp only [Site.owns,Site.field] at *
      omega
    rcases split with rfl|rfl
    · exact ⟨_,ready.header⟩
    · exact ⟨_,ready.field.present⟩
  · have split : i = n.root ∨ i = n.data.block ∨ i = n.next.block := by
      simp only [Node.owns,Node.data,Node.next] at *
      omega
    have node := ready.layout.nodes n hx
    rcases split with rfl|rfl|rfl
    · exact ⟨_,node.header⟩
    · obtain ⟨_,eq⟩ := node.data
      exact ⟨_,eq⟩
    · obtain ⟨_,eq⟩ := node.next
      exact ⟨_,eq⟩

/-- Consume the actual five head tickets. Recover the container and
    remaining chain and preserve every old tombstone. -/
theorem exchange {u : Store m} {n : Node} {j : Nat}
    (ready : Ready u.val s (n::ys) phase) (sub : ∀ a ∈ n::ys, a ∈ xs) :
    (model γ m s xs phase).Change γ ⟨u,n::ys,j⟩ ⟨remove s u n ys,ys,j+1⟩ := by
  refine ⟨rfl,?_,?_,?_,?_,?_⟩
  · exact representation.exchange ready.layout ready.detach
      (fun _ inside => .inl (inside_cons.mpr (.inr inside))) (fun _ _ away => unchanged away)
  · intro x eq i own
    have h : n = x := (List.cons.inj eq).1
    subst x
    exact ready.released own
  · intro i dead
    have away : ¬footprint s (n::ys) i := by
      intro mem
      obtain ⟨_,present⟩ := presentAt ready mem
      change u.val.blocks[i]? = some none at dead
      rw [dead] at present
      cases present
    exact (unchanged (u := u.val) away).trans dead
  · intro x mem i own
    have insideTail : inside ys i := ⟨x,mem,own⟩
    exact detach.same
      (by rintro rfl; exact ready.detach.distinct _ s.ownsField insideTail)
      (fun head => ready.disjoint head (.inr insideTail))
  · intro i away
    apply unchanged
    rintro (site|⟨x,hx,own⟩)
    · exact away (.inl site)
    · exact away (.inr ⟨x,sub _ hx,own⟩)

private theorem body {u : Memory} {n : Node} {j : Nat}
    (ready : Ready u s (n::ys) phase) (ok : phase = .live ∨ phase = .destroying)
    (room : (shell u s j).blocks.size < 2^31) :
    Exec p iteration (shell u s j) (shell (detach u s n ys) s (j+1)) := by
  have frame := exposed ready j
  apply Flow.withPointer (mid := shell (detach u s n ys) s j) (a := n.loc) room (nz frame)
  · refine (receiver ((frame.place ?_ _).inside ready ok)).read
      (PointerLocal.slot _ _ (frame.slot ready.headSlot)) (by intro eq; cases eq)
    decide
  apply Flow.next
  · refine (receiver ((frame.place ?_ _).inside ready ok)).write (z := .ptr (top ys))
      (PointerLocal.slot _ _ (frame.slot ready.headSlot)) ?_
    · decide
    apply readMember (PointerLocal.read (nz frame) frame.self.runtime)
    · refine (saved (count := j) ready ok ?_).2.designate; decide
    · refine (saved (count := j) ready ok ?_).2.link; decide
    · refine (saved (count := j) ready ok ?_).2.next; decide
    · intro eq; cases eq
  erw [moved ready]
  apply Flow.next
  · apply Exec.discard
    apply NodeAt.delete (reach ready j _)
    exact PointerLocal.read (nz (exposed ready.advance j)) (exposed ready.advance j).self.runtime
  exact Flow.endAt (freed ready)

theorem laws (link : Header.Linked library p) (ok : phase = .live ∨ phase = .destroying) :
    (model γ m s xs phase).Laws γ (site link) := by
  constructor
  · intro z live
    exact (show Ready z.state.val s z.rest phase from live.owns.1).runtime
  · intro z live x mem i own
    exact presentAt (show Ready z.state.val s z.rest phase from live.owns.1)
      (.inr ⟨x,mem,own⟩)
  · rintro ⟨u,ys,j⟩ live
    have ready : Ready u.val s ys phase := live.owns.1
    have frame := exposed ready j
    have cur := frame.inside ready ok
    have test : Eval p condition (shell u.val s j) (boolean (!ys.isEmpty)) (shell u.val s j) := by
      apply NullTest.nonempty (base (frame.ready ready).chain) (frame.guard live.owns.2) rfl
        (fun _ _ => rfl)
      · exact (receiver cur).read cur.head (by intro eq; cases eq)
      · exact Eval.cast Eval.lit (by decide) rfl
    cases ys <;> exact OrdinaryEval.plain test
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := shape move
    have room : (shell u.val s j).blocks.size +
        (model γ m s xs phase).cost u (n::ys) ≤ 2^31 := live.room
    rw [cost,List.length_cons] at room
    exact fun k vs _ => body (u := u.val) (j := j) (n := n) (ys := ys) live.owns.1 ok (by omega) k vs
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := shape move
    have count : j + (n::ys).length = xs.length := live.holds.1.1
    exact ⟨by change j+1 + ys.length = xs.length; rw [List.length_cons] at count; omega,
      live.holds.1.2.1,fun a ha => live.holds.1.2.2 a (.tail _ ha)⟩
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := shape move
    have ready : Ready u.val s (n::ys) phase := live.owns.1
    exact ⟨ready.detach,ready.detach_guard live.owns.2⟩
  · intro z t _ move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := shape move
    rfl
  · intro z t live move
    obtain ⟨u,n,ys,j,rfl,rfl⟩ := shape move
    exact exchange live.owns.1 live.holds.1.2.2

theorem start (h : Ready m s xs phase) (g : Guarded m)
    (room : m.blocks.size + 1 + xs.length ≤ 2^31) :
    (model γ m s xs phase).Live (first m xs) := by
  refine ⟨⟨⟨Nat.zero_add _,rfl,fun _ hx => hx⟩,rfl⟩,⟨h,g⟩,?_⟩
  change (shell m s 0).blocks.size + (model γ m s xs phase).cost ⟨m,rfl⟩ xs ≤ 2^31
  rw [cost]
  simpa only [shell,enter_size,padded_size,frame_size,Method.Arg.cost,Nat.add_zero] using room

theorem exhausted {z : Mark m} (no : ((model γ m s xs phase).turn z).flag = false) :
    z.rest = [] := by
  rcases z with ⟨u,ys,j⟩
  rcases ys with _|⟨n,ys⟩
  · rfl
  · cases no

/-- The WhileDrain judgment includes every released member in either phase. -/
theorem traversal (γ : GName) (link : Header.Linked library p) (h : Ready m s xs phase)
    (ok : phase = .live ∨ phase = .destroying) (g : Guarded m)
    (room : m.blocks.size + 1 + xs.length ≤ 2^31) (ordinary : Object.Ordinary k) :
    Traversal p position.statement (shell m s 0) k vs (drain m s xs) xs.length
      (fun final out => out = shell final s xs.length)
      (fun _ out => Ready out s [] phase ∧ ∀ j, inside xs j → out.blocks[j]? = some none) := by
  let M := model γ m s xs phase

  have eq : M.slots (first m xs) = xs.length := cost γ s xs phase ⟨m,rfl⟩ xs
  have lo := laws (γ := γ) (m := m) (xs := xs) (s := s) link ok
  rw [← eq]
  apply lo.traversal (start h g room) ordinary
  intro z finish
  have empty := exhausted finish.stop.seen.checked.1
  have last : drain z.state.val s z.rest = drain m s xs := finish.result
  have count : z.paid + z.rest.length = xs.length := finish.stop.seen.holds.1.1
  have ready : Ready z.state.val s z.rest phase := finish.stop.seen.owns.1
  have shellEq : M.tested z = shell z.state.val s z.paid := by
    unfold JointLoop.Model.tested
    simp only [JointLoop.Model.turn,empty,JointLoop.Decision.fee]
    rfl
  rw [empty,drain] at last
  rw [empty] at ready count
  rw [List.length_nil,Nat.add_zero] at count
  change M.tested z = shell (drain m s xs) s (M.slots (first m xs)) ∧
    Ready (M.tested z) s [] phase ∧ ∀ j, inside xs j → (M.tested z).blocks[j]? = some none
  rw [shellEq,eq,←last,←count]
  have restore := exposed ready z.paid
  refine ⟨rfl,restore.ready ready,?_⟩
  obtain ⟨gone,split,dead⟩ := finish.history.split
  change xs = gone ++ z.rest at split
  rw [empty,List.append_nil] at split
  rintro j ⟨n,mem,own⟩
  have released : z.state.val.blocks[j]? = some none := dead n (split ▸ mem) j own
  exact (restore.prior _ (Array.getElem?_eq_some_iff.mp released).choose).trans released

def tail (k : Code) : Code := .leave :: .endCall clearName .void :: .barrier :: k

theorem enter {info : Info} {order : List Nat} {args : Stack}
    (link : Header.Linked library p) (h : Ready m s xs)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (given : gather order args = ([.ptr s.loc],vs)) :
    To p (.live (.invoke info clearName order :: k) args m)
      (.live (loopTest condition iteration .skip ++ tail k) vs (shell m s 0)) := by
  have found : p.funcs.find? (·.name == clearName) =
      some ⟨clearName,[⟨"this",.ptr (.record cls),false⟩],.void,.seq [.block [position.statement]],true⟩ :=
    (clearDecl.link link).found
  have self := callable h (.inl rfl)
  refine (Method.enter_checked (arg := .none) rfl found (ordinary m _) self.runtime room
    trivial self.derived self.valid self.name given).trans ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  exact Segment.one rfl rfl

theorem leave {u : Memory} {j : Nat} :
    To p (.live (tail k) vs (shell u s j))
      (.live k (.unit::vs) (Method.padded u (1+j))) := by
  rw [Nat.add_comm 1 j]
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.padded (Method.frame cls s.loc .none u) j)) ?_ rfl ?_
  · change [fallthrough clearName .void _ _ _] = _
    simp [fallthrough,show clearName ≠ "main" by decide]
    rfl
  exact (Method.leave_padded rfl j).trans (Segment.one rfl rfl)

/-- Recover the public physical effect from the same joint endpoint.
    The release clause uses the prefix proof, even for a multi-node list. -/
theorem effect {z : Mark m} (before : Ready m s xs)
    (done : (model γ m s xs .live).Cleanup (first m xs) z) :
    Effect m ((model γ m s xs .live).returned z) s xs .clear := by
  let M := model γ m s xs .live
  have empty := exhausted done.stopped
  have last : drain z.state.val s z.rest = drain m s xs := done.result
  rw [empty,drain] at last
  have count : M.finalCount z = xs.length + 1 := by
    rw [done.count]
    change 1 + (0 + M.cost ⟨m,rfl⟩ xs) = xs.length + 1
    rw [cost,Nat.zero_add,Nat.add_comm]
  refine ⟨done.scopes,done.total.trans (congrArg (m.blocks.size + ·) count),
    fun j lt away _ => done.outside j lt away,?_,fun j lo hi _ => done.locals j lo hi,?_,done.dead⟩
  · obtain ⟨gone,split,retired⟩ := done.split
    change xs = gone ++ z.rest at split
    rw [empty,List.append_nil] at split
    rintro j ⟨n,mem,own⟩
    exact retired n (split ▸ mem) j own
  · intro j b live kept
    obtain ⟨cells,hb⟩ := IntList.drain.shape before live kept
    change ∃ cells, (Method.padded z.state.val (M.finalCount z)).blocks[j]? = some (some {b with cells})
    rw [last]
    exact ⟨cells,(Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose _).trans hb⟩

/-- Public invocation over every linked implementation and ordinary
    continuation. The concrete entry and return paths bracket the loop. -/
theorem clear (link : Header.Linked library p) : Offers p .clear := by
  intro γ m s xs k vs ordinary live _ room info order args given
  have see : heap γ m ∗ (concrete.own γ s xs ∗ IntList.Action.clear.input γ) ⊢
      ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,P,-⟩
    iapply representation.ready live.1 $$ [$W $P]
  apply Rule.inspect see
  intro ready
  change m.blocks.size + (xs.length+1) ≤ 2^31 at room
  let M := model γ m s xs .live
  have init : M.Live (first m xs) := start ready live.2.1 (by omega)
  have lo : M.Laws γ (site link) := laws link (.inl rfl)
  have launch := enter (info := info) link ready ordinary (by omega) given
  have leaveStep : ∀ z, M.Finished γ (site link) (first m xs) z (M.answer (first m xs)) →
      To p (.live (tail k) vs (M.tested z)) (.live k (.unit::vs) (M.returned z)) := by
    intro z _
    rcases z with ⟨u,ys,j⟩
    cases ys <;> exact leave (u := u.val) (s := s) (j := j)
  have path := lo.rule init (tail := tail k) (exit := fun _ => .value .unit)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) ordinary launch leaveStep
  apply Rule.consequence path
  · exact sep_emp.mp
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,rfl,rfl,rfl⟩
  have empty := exhausted done.stopped
  have spec := effect ready done
  have after : Ready (M.returned z) s [] := by
    have finalReady : Ready z.state.val s z.rest := done.ready.1
    rw [empty] at finalReady
    exact finalReady.transport
      (fun _ mem => Object.holes_at (finalReady.layout.owned mem) _) finalReady.runtime
  change representation γ s z.rest ⊢
    ⌜Exit.value .unit = .value (IntList.Action.clear.result xs) ∧ ([] : Word) = [] ∧
      concrete.live (M.returned z) s [] ∧ Effect m (M.returned z) s xs .clear⌝ ∗
      representation γ s [] ∗ emp
  rw [empty]
  exact sep_intro_emp_valid_left
    (pure_intro ⟨rfl,rfl,after.live (spec.dead 0 live.2.1),spec⟩) sep_emp.mpr

#print axioms exchange
#print axioms laws
#print axioms traversal
#print axioms clear
end Theseus.Tests.JointDrain
