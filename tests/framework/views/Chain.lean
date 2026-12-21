import Theseus.Framework.Segments
import Theseus.Applications.ChainPublic
import Theseus.Library.IntList.Link
import Theseus.Logic.CheckedBatch

/-! Specialize the segment laws to the dynamic root, scalar payload and
next pointer in the imported IntList. Equal values do not collapse nodes. -/
noncomputable section
namespace Theseus.Tests.ChainView
open Framework.Segments Logic Logic.Indexed Library Library.IntList Iris Iris.BI
local bi (IProp CppGF)

def shape : Shape Node where
  loc := Node.loc
  link := Node.next
  element := nodeTy
  generation _ := 0
  owns := Node.owns
  issue := node
  root n := ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  pointer n a := by simp [node,ptrTy]
  unique := node.unique
  owner := node.owner_mem
  member := node.member

variable {γ : GName} {s : Site} {n : Node} {xs ys : List Node} {a b : Addr}
  {m out : Memory} {p : Program}

theorem first (xs : List Node) : shape.front xs .null = top xs := by cases xs <;> rfl

theorem issued (xs : List Node) : shape.rows xs .null = nodes xs := by
  induction xs with
  | nil => rfl
  | cons n xs ih => rw [Shape.rows,first,ih]; rfl

theorem chain_eq : shape.path γ xs .null = chain γ xs := by
  rw [shape.tickets_eq,issued,chain.tickets_iff.to_eq]

theorem closed : shape.segment γ (top xs) xs .null = shape.path γ xs .null := by
  apply BIBase.BiEntails.to_eq
  unfold Shape.segment
  constructor
  · iintro ⟨-,P⟩; iexact P
  · iintro P
    iframe P
    ipureintro; exact ⟨(first _).symm,.inl rfl⟩

def own (γ : GName) (s : Site) (xs : List Node) :=
  iprop(tickets γ (container s (top xs)) ∗ shape.segment γ (top xs) xs .null)

theorem own_eq : own = representation := by
  funext γ s xs
  rw [own,closed,chain_eq,representation]

/-- Reuse the physical layout and address obligations, checking the new
spatial part independently against the original assertion. -/
def view : View :=
  {concrete with
    own := own
    disjoint := by
      intro γ s xs t ys
      rw [own_eq]
      exact representation.disjoint}

theorem view_eq : view = concrete := by
  have ext (u v : View) (live : u.live = v.live) (same : u.own = v.own) : u = v := by
    cases u; cases v; cases live; cases same; rfl
  exact ext _ _ rfl own_eq

theorem imported (link : Header.Linked library p) : Spec p view := by
  rw [view_eq]
  exact implementation link

theorem reverse (link : Header.Linked library p) (k : Code) (vs : Stack)
    (ord : Object.Ordinary k) (live : view.live m s xs)
    (room : m.blocks.size + (xs.length + 2) ≤ 2^31) :
    Invocation γ p reverseName [.ptr s.loc] m iprop(own γ s xs ∗ Action.reverse.input γ)
      k vs (post view γ m s xs .reverse) := by
  rw [view_eq] at live
  rw [own_eq,view_eq]
  exact Applications.Nodes.reverse link _ _ _ _ _ _ ord live trivial room

theorem acyclic (layout : ∀ x ∈ xs, NodeLayout m x) :
    heap γ m ∗ shape.path γ xs .null ⊢
      ⌜(xs.map Node.loc).Nodup ∧ Path m xs.length (top xs) .null ∧
        ∀ a, reaches m (top xs) a → ∀ k, ¬ Path m (k+1) a a⌝ := by
  iintro ⟨W,C⟩
  ihave %sep := shape.children $$ C
  ihave %now := shape.current $$ [$W $C]
  ipureintro
  unfold Shape.Current at now
  rw [issued] at now
  have held := nodes.read layout now
  exact ⟨shape.identities sep,held.to_null,fun _ reach _ => held.acyclic sep reach⟩

theorem readLink :
    heap γ m ∗ shape.path γ (n::xs) .null ⊢ ⌜m.load (.loc n.next) = .ok (.ptr (top xs))⌝ := by
  iintro H
  ihave %now := shape.current $$ H
  ipureintro
  rw [← first]
  exact shape.successor now

theorem preserve (h : Chain m xs) (keep : ∀ j, inside xs j → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : shape.Current out xs .null := by
  refine shape.frame (m := m) ?_ keep rt
  rw [Shape.Current,issued]
  exact fun _ _ mem => nodes.valid h mem

/-- First store in the reversal body. The root and the member allocation
are both retained while only the pointer value is overwritten. -/
theorem moveHead (h : Turn m s (n::xs) ys) :
    heap γ m ∗ tickets γ (container s n.loc) ⊢ |==>
      (heap γ (IntList.advance m s n xs) ∗ tickets γ (container s (top xs))) := by
  simp only [container,tickets]
  have store := Indexed.write (γ := γ) (w := .ptr (top xs)) h.pending.headSlot trivial
  unfold cell at store
  iintro ⟨W,R,F,H,-⟩
  imod store $$ [$W $H] with ⟨W,H⟩
  imodintro
  unfold IntList.advance
  iframe

/-- Second store. The old link is consumed with its node's other
permissions. Turn.placed supplies physical validity of the new link. -/
theorem redirect (h : Turn m s (n::xs) ys) :
    heap γ (IntList.advance m s n xs) ∗ shape.path γ [n] (top xs) ⊢ |==>
      (heap γ (IntList.flip m s n xs ys) ∗ shape.path γ [n] (top ys)) := by
  apply shape.exchange
  · intro x mem tail
    cases List.mem_singleton.mp mem
    exact node.covers h.pending.held.layout
  · exact List.pairwise_singleton _ _
  · intro k e mem
    rw [Shape.rows,Shape.rows,List.append_nil] at mem
    exact node.valid h.placed mem
  · exact fun _ mem => .inl mem
  · intro j _ outside
    have ne : n.next.block ≠ j := by
      rintro rfl
      exact outside ⟨n,.head _,n.ownsNext⟩
    simp [IntList.flip,put,ne]
  · exact h.placed.next.runtime

theorem takeNode :
    shape.path γ (n::xs) .null =
      iprop(shape.path γ [n] (top xs) ∗ shape.path γ xs .null) := by
  rw [← first]
  exact shape.path_append γ [n] xs .null

theorem turn (h : Turn m s (n::xs) ys) :
    heap γ m ∗ own γ s (n::xs) ∗ shape.path γ ys .null ⊢ |==>
      (heap γ (IntList.flip m s n xs ys) ∗ own γ s xs ∗ shape.path γ (n::ys) .null) := by
  simp only [own,closed]
  rw [takeNode,takeNode (xs := ys),show top (n::xs) = n.loc from rfl]
  iintro ⟨W,⟨R,N,X⟩,Y⟩
  imod moveHead h $$ [$W $R] with ⟨W,R⟩
  imod redirect h $$ [$W $N] with ⟨W,N⟩
  imodintro
  iframe

theorem finish (h : Turn m s [] ys) :
    heap γ m ∗ own γ s [] ∗ shape.path γ ys .null ⊢ |==>
      (heap γ (publish m s ys) ∗ own γ s ys) := by
  have store := Indexed.write (γ := γ) (w := .ptr (top ys)) h.pending.field trivial
  unfold cell at store
  simp only [own,closed,container,tickets]
  iintro ⟨W,⟨⟨R,F,H,-⟩,-⟩,Y⟩
  imod store $$ [W H] with ⟨W,H⟩
  · iframe
  imodintro
  unfold publish
  rw [show Addr.null = top [] from rfl]
  iframe

/-- Walk the decreasing pending list, moving the same node at each step.
Only the final store publishes the completed head. -/
theorem assemble (h : Turn m s xs ys) :
    heap γ m ∗ own γ s xs ∗ shape.path γ ys .null ⊢ |==>
      (heap γ (stitch m s xs ys) ∗ own γ s (xs.reverse ++ ys)) := by
  induction xs generalizing ys m with
  | nil => exact finish h
  | cons n xs ih =>
    rw [stitch,reverse_progress]
    iintro H
    imod turn h $$ H with H
    iapply ih h.step $$ H

theorem recovered (h : Ready m s xs) :
    heap γ m ∗ own γ s xs ⊢ |==> (heap γ (reversed m s xs) ∗ own γ s xs.reverse) := by
  have loop := assemble (γ := γ) h.turn
  rw [List.append_nil,Shape.path,sep_emp.to_eq] at loop
  have pad : heap γ (stitch m s xs []) ⊢ heap γ (reversed m s xs) :=
    heap.transport (fun _ _ mem =>
      (Object.holes_at (Array.getElem?_eq_some_iff.mp mem).choose _).trans mem) h.reverse.runtime
  iintro H
  imod loop $$ H with ⟨W,R⟩
  imodintro
  iframe R
  iapply pad $$ W

/-- This second derivation keeps the original public target and execution
path. Its spatial update uses the segment operations above. -/
theorem reverseDerived (link : Header.Linked library p) : Applications.Nodes.Offers p .reverse := by
  intro γ m s xs k vs ordinary live _ room i order args given
  have see : heap γ m ∗ (concrete.own γ s xs ∗ Action.reverse.input γ) ⊢ ⌜Ready m s xs⌝ := by
    dsimp only [concrete]
    iintro ⟨W,C,-⟩
    iapply representation.ready live.1 $$ [$W $C]
  apply Rule.inspect see
  intro h
  change m.blocks.size + (xs.length + 2) ≤ 2^31 at room
  apply Rule.lift (exit := .value .unit) (out := reversed m s xs)
    (Applications.Nodes.reversePath link h live.2.1 given (ordinary m _) (by omega))
  have change := recovered (γ := γ) h
  rw [own_eq] at change
  dsimp only [post,concrete,Action.result,Action.next,Action.input,Action.output]
  iintro ⟨W,R,X⟩
  imod change $$ [$W $R] with ⟨W,R⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,h.reverse.live (h.reverse_effect.dead 0 live.2.1),h.reverse_effect⟩

theorem client : VerifiedMain program (· = 42) (fun _ => False) := by
  apply Client.verify entry (by decide) (by decide) (V := concrete)
  have ref := implementation linked
  refine ⟨ref.construct,?_,ref.destroy⟩
  intro op
  cases op with
  | reverse => exact reverseDerived linked
  | _ => exact ref.invoke _

def one : Node := ⟨1,42⟩
def two : Node := ⟨4,42⟩
def three : Node := ⟨7,9⟩

def receiver : Site := ⟨"xs",7⟩

def pairStore : Memory :=
  {blocks := #[none,some one.header,some (one.payload (.num 42)),some (one.link (.ptr two.loc)),
    some two.header,some (two.payload (.num 42)),some (two.link (.ptr .null)),
    some (receiver.header .live),some (receiver.member (.ptr one.loc))]}

theorem pairLayout : Layout pairStore receiver [one,two] := by
  refine ⟨by decide,rfl,⟨.ptr one.loc,rfl⟩,?_⟩
  intro x mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨by decide,rfl,⟨.num 42,rfl⟩,⟨.ptr two.loc,rfl⟩⟩
  · exact ⟨by decide,rfl,⟨.num 42,rfl⟩,⟨.ptr .null,rfl⟩⟩

/-- A concrete local state, independent of client entry reachability. -/
theorem equalPayloads : heap γ {} ⊢ |==>
    (heap γ (reversed pairStore receiver [one,two]) ∗ own γ receiver [two,one]) := by
  have grant : heap γ {} ⊢ |==> (heap γ pairStore ∗ tickets γ (resources receiver [one,two])) :=
    issue_checked (by decide) rfl
  iintro W
  imod grant $$ W with ⟨W,T⟩
  ihave R := representation.tickets_iff.2 $$ T
  ihave %ready := representation.ready pairLayout $$ [$W $R]
  have result := recovered (γ := γ) ready
  rw [own_eq] at result ⊢
  rw [show [one,two].reverse = [two,one] from rfl] at result
  iapply result $$ [$W $R]

theorem cut :
    shape.segment γ one.loc [one,two,three] .null ⊢
      ⌜shape.clear [one] .null⌝ ∗ shape.segment γ one.loc [one] two.loc ∗
      shape.segment γ two.loc [two,three] .null :=
  shape.split (xs := [one]) (ys := [two,three])

theorem rejoin :
    shape.segment γ one.loc [one] two.loc ∗ shape.segment γ two.loc [two,three] .null ⊢
      shape.segment γ one.loc [one,two,three] .null :=
  shape.append (xs := [one]) (ys := [two,three]) (.inl rfl)

theorem exposeFirst :
    shape.segment γ one.loc [one,two] .null ⊣⊢
      ⌜one.loc = one.loc ∧ shape.clear [one] .null⌝ ∗ tickets γ (node one two.loc) ∗
        shape.segment γ two.loc [two] .null := shape.expose

theorem backEdge : shape.clear [one] two.loc ∧ shape.clear [two] one.loc ∧
    ¬shape.clear [one] one.loc := by
  simp [Shape.clear,Shape.inside,shape,Node.owns,Node.loc,Addr.null,one,two]

theorem cycle : shape.segment γ one.loc [one,two] one.loc ⊢ False := by
  unfold Shape.segment
  iintro ⟨%edge,-⟩
  exact (backEdge.2.2 ((shape.clear_append (xs := [one]) (ys := [two])).mp edge.2).1).elim

theorem sharedChild :
    shape.path γ [one,three] .null ∗ shape.path γ [two,three] .null ⊢ False := by
  iintro H
  ihave %apart := shape.disjoint $$ H
  exact (apart three.root ⟨three,by simp,shape.root three⟩
    ⟨three,by simp,shape.root three⟩).elim

#print axioms own_eq
#print axioms imported
#print axioms client
#print axioms reverse
#print axioms acyclic
#print axioms readLink
#print axioms preserve
#print axioms turn
#print axioms reverseDerived
#print axioms equalPayloads
#print axioms cut
#print axioms rejoin
#print axioms exposeFirst
#print axioms backEdge
#print axioms cycle
#print axioms sharedChild
end Theseus.Tests.ChainView
