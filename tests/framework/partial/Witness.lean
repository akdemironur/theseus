import tests.framework.partial.Check

/-! Concrete states for the coupled traversal. Construct the initial
    inventory and keep a second caller integer live across the operation.
    These are witnesses at an open call boundary. -/
noncomputable section
namespace Theseus.Tests.JointPartial.Witness
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open JointDrain (Mark first remove)
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def receiver : Site := ⟨"list",1⟩
def ref : Addr := ⟨3,0⟩
def other : Addr := ⟨4,0⟩
def x : Node := ⟨5,1⟩
def y : Node := ⟨8,3⟩
def z : Node := ⟨11,7⟩
def input := [x,y,z]

def scalar (name : String) (g : Nat) (n : Int) : Block :=
  { storage := .auto, localDecl := some name, generation := g, size := 1, ty := some .int,
    fill := .uninit, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num n) }

def caller : Scope :=
  { names := [("other",other),("key",ref),("list",receiver.loc)], owned := [4,3,1],
    exits := [(dtorName,.loc receiver.loc)] }

def populated (key : Int) : Memory :=
  ⟨#[none,some (receiver.header .live),some (receiver.member (.ptr x.loc)),
    some (scalar "key" 0 key),some (scalar "other" 2 43),
    some x.header,some (x.payload (.num x.value)),some (x.link (.ptr y.loc)),
    some y.header,some (y.payload (.num y.value)),some (y.link (.ptr z.loc)),
    some z.header,some (z.payload (.num z.value)),some (z.link (.ptr .null))],[caller]⟩

def vacant : Memory :=
  ⟨#[none,some (receiver.header .live),some (receiver.member (.ptr .null)),
    some (scalar "key" 0 7),some (scalar "other" 2 43)],[caller]⟩

structure Initial (m : Memory) (xs : List Node) (key : Int) : Prop where
  ready : Ready m receiver xs
  guard : Guarded m
  outside : ¬footprint receiver xs ref.block
  keySlot : Slot m ref (scalar "key" 0 key) 0 .int .live (.num key)
  disjoint : ¬footprint receiver xs other.block
  frame : Slot m other (scalar "other" 2 43) 2 .int .live (.num 43)
  room : m.blocks.size + (2*(consumed key xs).length+2) ≤ 2^31

theorem filled (key : Int) : Initial (populated key) input key := by
  have ready : Ready (populated key) receiver input := by
    refine ⟨by decide,rfl,?_,.cons ⟨by decide,rfl,?_,?_⟩
      (.cons ⟨by decide,rfl,?_,?_⟩ (.cons ⟨by decide,rfl,?_,?_⟩ .nil)),?_,?_⟩
    all_goals first
      | exact ⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩
      | simp [input,separated,Node.owns,Site.owns,x,y,z,receiver] <;> (repeat' first | apply And.intro | (intro h) | omega)
  refine ⟨ready,rfl,?_,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    ?_,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,?_⟩
  · simp [footprint,input,Node.owns,Site.owns,x,y,z,receiver,ref]
  · simp [footprint,input,Node.owns,Site.owns,x,y,z,receiver,other]
  · have count := congrArg List.length (partition key input)
    rw [List.length_append] at count
    change 3 = _ at count
    change 14 + _ ≤ 2^31
    omega

theorem empty : Initial vacant [] 7 := by
  refine ⟨⟨by decide,rfl,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    .nil,.nil,by simp⟩,rfl,?_,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    ?_,⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩,by decide⟩
  · simp [footprint,Site.owns,receiver,ref]
  · simp [footprint,Site.owns,receiver,other]

variable {m : Memory} {xs : List Node} {key : Int} {γ : GName}

def pre (γ : GName) (xs : List Node) (key : Int) :=
  iprop(representation γ receiver xs ∗ integer γ ref 0 key ∗ integer γ other 2 43)

theorem Initial.issue (h : Initial m xs key) : ⊢ |==> ∃ γ, heap γ m ∗ pre γ xs key := by
  let batch := (cellKey other,Entry.cell 2 .int .live (.num 43)) ::
    (cellKey ref,Entry.cell 0 .int .live (.num key)) :: resources receiver xs
  have unique : (batch.map Prod.fst).Nodup := by
    simp only [batch,List.map_cons,List.nodup_cons,List.mem_cons]
    exact ⟨fun mem => mem.elim (by intro eq; cases eq)
      (fun tail => h.disjoint (resources.member tail)),fun tail => h.outside (resources.member tail),
      resources.unique.mpr ⟨h.ready.sep,h.ready.distinct⟩⟩
  have valid : ∀ k e, (k,e) ∈ batch → Valid m k e := by
    intro k e mem
    simp only [batch,List.mem_cons,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|tail
    · exact .element h.frame
    · exact .element h.keySlot
    exact resources.valid h.ready tail
  let noFacts : Facts := fun _ _ => False
  imod inventory.allocate noFacts with ⟨%γ,W⟩
  have grant := Batch.issue (γ := γ) (P := noFacts) unique valid
    (fun _ _ bad => False.elim bad) (fun _ _ bad => False.elim bad)
  simp only [batch,tickets] at grant
  imod grant $$ W with ⟨W,F,K,T⟩
  ihave R := representation.tickets_iff.2 $$ T
  imodintro
  iexists γ
  unfold heap pre integer cell
  iframe

/-- An explicit unrelated resource in addition to the implicit caller
    frame in Rule. Both original integer tickets return unchanged. -/
theorem Initial.invoke (h : Initial m xs key) {k : Code} {vs : Stack} (ordinary : Object.Ordinary k) :
    Invocation γ program drainDecl.key [.ptr receiver.loc,.loc ref] m (pre γ xs key) k vs
      (fun e out word => iprop(post γ m receiver xs ref 0 key e out word ∗ integer γ other 2 43)) := by
  intro info order args given
  have call := drainUntil (γ := γ) (g := 0) ordinary (h.ready.live h.guard) h.outside h.room
    info order args given
  exact Rule.consequence (call.frame (integer γ other 2 43)) sep_assoc.mpr (fun _ _ _ => .rfl)

def Whole (γ : GName) (m : Memory) (xs : List Node) (key : Int) (spent : Nat) (remaining : List Node) :=
  ∃ out, Result m out receiver xs key ∧ out.blocks.size = m.blocks.size + spent ∧
    suffix key xs = remaining ∧
    out.blocks[other.block]? = m.blocks[other.block]? ∧
    (∀ info order args, gather order args = ([.ptr receiver.loc,.loc ref],[]) →
      To program (.live [.invoke info drainDecl.key order] args m) (.live [] [.unit] out)) ∧
    iprop(heap γ m ∗ pre γ xs key ⊢ |==> (heap γ out ∗ pre γ remaining key))

/-- Retain the actual Segment, and use the same endpoint to perform the
    update. The selected call has a fixed ordinary external continuation. -/
theorem Initial.whole (h : Initial m xs key) (γ : GName) :
    Whole γ m xs key (2*(consumed key xs).length+2) (suffix key xs) := by
  let D := model γ m receiver xs ref key
  have init : D.Live (first m xs) := start h.ready h.guard h.outside h.keySlot h.room
  have lo : D.Laws γ site := laws
  have ordinary : Object.Ordinary [] := fun _ _ => rfl
  obtain ⟨last,finish,paid,run⟩ := lo.atTest (vs := []) (k := tail []) init ordinary
  obtain ⟨same,spec⟩ := endpoint (lo.cleanup init finish paid)
  refine ⟨D.returned last,spec,spec.size,rfl,
    spec.outside _ (Array.getElem?_eq_some_iff.mp h.frame.present).choose h.disjoint,?_,?_⟩
  · intro info order args given
    have room := h.room
    have begin := enter (info := info) h.ready h.keySlot ordinary (by omega) given
    exact begin.trans (run.trans (leave last))
  · change heap γ m ∗ pre γ xs key ⊢ |==> (heap γ (D.returned last) ∗ pre γ (suffix key xs) key)
    rw [← same]
    dsimp only [pre]
    iintro ⟨W,R,K,F⟩
    have update : heap γ m ∗ representation γ receiver xs ⊢ |==> (heap γ last.state.val ∗
        representation γ receiver last.rest) := finish.history.update
    have restore : heap γ last.state.val ∗ representation γ receiver last.rest ⊢
        heap γ (D.returned last) ∗ representation γ receiver last.rest := finish.stop.frame
    imod update $$ [$W $R] with H
    ihave ⟨W,R⟩ := restore $$ H
    imodintro
    iframe

theorem partialRun (γ : GName) : Whole γ (populated 7) input 7 6 [z] := (filled 7).whole γ
theorem completeRun (γ : GName) : Whole γ (populated 9) input 9 8 [] := (filled 9).whole γ
theorem emptyRun (γ : GName) : Whole γ vacant [] 7 2 [] := empty.whole γ

#print axioms Initial.issue
#print axioms Initial.invoke
#print axioms partialRun
#print axioms completeRun
#print axioms emptyRun
end Theseus.Tests.JointPartial.Witness
