import tests.framework.partial.Library
import tests.framework.JointDrain

/-! Primitive effects at the imported drain_until site. The first conjunct
    calls a method, so even a short-circuited guard spends one slot. -/
noncomputable section
namespace Theseus.Tests.JointPartial
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList Applications.Nodes

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def moreDecl := cpp_select% (select program_declarations (.method cls "more")
  (some "bool () const noexcept"))
def drainDecl := cpp_select% (select program_declarations (.method cls "drain_until")
  (some "void (const int &) noexcept"))
def headField := cpp_select% (Framework.field program_declarations cls "head")
def payloadField := cpp_select% (Framework.field program_declarations nodeCls "value")
def nextField := cpp_select% (Framework.field program_declarations nodeCls "next")

theorem selectedLayout :
    headField.layout.record.fields = [⟨"d4",ptrTy,false⟩] ∧
    headField.layout.record.dtor = some dtorName ∧
    payloadField.layout.record.fields = [⟨"d2",.int,false⟩,⟨"d3",ptrTy,false⟩] ∧
    payloadField.layout.record.dtor = none ∧ payloadField.layout = nextField.layout ∧
    headField.slot = 0 ∧ payloadField.slot = 0 ∧ nextField.slot = 1 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def position := cpp_select% (loopSite drainDecl 0)
def condition := cpp_select% (Part.test position.statement)
def iteration := cpp_select% (Part.statement position.statement 0)
def moreCall := cpp_select% (Part.operand condition 0)
def mismatch := cpp_select% (Part.operand condition 1)
abbrev keyId := (cpp_select% (Part.formal drainDecl.fn 1)).id
abbrev nodeId := (cpp_select% (Part.binding (cpp_select% (Part.statement iteration 0)))).1.id

def site : JointLoop.Site program := ⟨drainDecl,position,condition,iteration,rfl⟩

variable {m : Memory} {s : Site} {a : Addr} {xs : List Node} {n : Node}
  {j g : Nat} {b : Block} {key : Int}

def active (m : Memory) (s : Site) (a : Addr) (j : Nat) :=
  (Method.padded (Method.frame cls s.loc (.ref keyId a) m) j).enter

theorem env (h : Ready m s xs) (j : Nat) : Environment m (active m s a j) s :=
  ((Environment.frame (arg := .ref keyId a) h (show keyId ≠ "this" by decide)).pad j).enter

theorem keyLookup : (active m s a j).lookup keyId = .ok (.loc a) := by
  simp [active,Memory.enter,Method.padded,Method.frame,Method.scope,
    Method.Arg.names,Memory.lookup,List.findSome?,List.lookup]
  rfl

theorem more (h : Ready m s xs) (guard : Guarded m)
    (room : (active m s a j).blocks.size + 1 ≤ 2^31) :
    OrdinaryEval program moreCall (active m s a j) (boolean (!xs.isEmpty))
      (Method.padded (active m s a j) 1) := by
  have frame := env (a := a) h j
  have ready := frame.ready h
  have obj := ready.layout.active (.inl rfl)
  have self : Eval program (cpp_select% (Part.operand moreCall 0)) (active m s a j)
      (.ptr s.loc) (active m s a j) := by
    apply Object.addressOf _ obj.address
    apply Eval.dereference _ obj.designate
    exact Eval.cast (Eval.cast (Eval.var frame.receiver) (by decide)
      (frame.self.load (by intro eq; cases eq))) (by decide) rfl
  intro k vs phase
  refine Arguments.call1.trans ((self _ _).trans ?_)
  apply Definition.observe (d := moreDecl) rfl rfl (callable ready (.inl rfl))
    (phase _ _) room rfl
  have inner := exposed ready 0
  have cur := inner.inside ready (.inl rfl)
  apply NullTest.nonempty (base (inner.ready ready).chain) (inner.guard (frame.guard guard)) rfl
    (fun _ _ => rfl)
  · exact (receiver cur).read cur.head (by intro eq; cases eq)
  · exact Eval.cast Eval.lit (by decide) rfl

theorem compareHead (h : Ready m s (n::xs)) (slot : Slot m a b g .int .live (.num key)) :
    OrdinaryEval program mismatch (active m s a j) (boolean (key != n.value)) (active m s a j) := by
  have frame := env (a := a) h j
  have cur := frame.inside h (.inl rfl)
  have node := (frame.ready h).first
  have read : Eval program (cpp_select% (Part.operand mismatch 1)) (active m s a j)
      (.num n.value) (active m s a j) :=
    readMember (b := n.loc) ((receiver cur).read cur.head (by intro eq; cases eq)) node.designate
      (by simp only [Memory.member,node.recordAt]; rfl) node.data (by intro eq; cases eq)
  refine Guard.unequal (OrdinaryEval.plain
    (eval_read (Eval.var keyLookup) (frame.slot slot) (by intro eq; cases eq))) read read rfl ?_
  intro term form
  cases form with
  | cast _ _ inside => cases inside

def keepGoing (key : Int) : List Node → Bool
  | [] => false
  | n::_ => key != n.value

theorem guardPath (h : Ready m s xs) (guard : Guarded m)
    (slot : Slot m a b g .int .live (.num key))
    (room : (active m s a j).blocks.size + 1 ≤ 2^31) :
    OrdinaryEval program condition (active m s a j) (boolean (keepGoing key xs))
      (Method.padded (active m s a j) 1) := by
  cases xs with
  | nil => exact Guard.andSkip (more h guard room)
  | cons n xs =>
    apply Guard.andThen (more h guard room)
    change OrdinaryEval program mismatch
      (Method.padded (Method.padded (Method.body cls s.loc (.ref keyId a) m) j) 1)
      (boolean (key != n.value))
      (Method.padded (Method.padded (Method.body cls s.loc (.ref keyId a) m) j) 1)
    rw [Method.padded_add]
    exact compareHead (j := j+1) h slot

private theorem movedHead (h : Ready m s (n::xs)) :
    put (savedPtr (active m s a j) nodeId nodeTy n.loc)
      s.field (s.member (.ptr n.loc)) (.ptr (top xs)) =
    savedPtr (active (IntList.advance m s n xs) s a j) nodeId nodeTy n.loc := by
  unfold savedPtr
  rw [PointerLocal.commute _ _ _ ((env (a := a) h j).slot h.headSlot)]
  unfold active IntList.advance
  rw [put_enter,put_pad ((Environment.frame (arg := .ref keyId a) h
    (show keyId ≠ "this" by decide)).slot h.headSlot),put_frame h.headSlot]

private theorem savedNode (h : Ready m s (n::xs)) :
    NodeAt (savedPtr (active (IntList.advance m s n xs) s a j) nodeId nodeTy n.loc)
      n (top xs) := by
  have inner := env (a := a) h.advance j
  have bound := h.held.layout.bound
  have node := h.held.transport (fun i own => inner.prior i (Nat.lt_of_le_of_lt own.2 bound))
    inner.self.runtime
  exact node.transport (fun _ own => PointerLocal.prior _ _
    (Nat.lt_of_le_of_lt own.2 node.layout.bound)) (PointerLocal.runtime _ _ node.data.runtime)

private theorem released (h : Ready m s (n::xs)) :
    erase (savedPtr (active (IntList.advance m s n xs) s a j) nodeId nodeTy n.loc) n =
    savedPtr (active (detach m s n xs) s a j) nodeId nodeTy n.loc := by
  have bound := h.held.layout.bound
  have lt : n.root+2 <
      (Method.frame cls s.loc (.ref keyId a) (IntList.advance m s n xs)).blocks.size := by
    rw [frame_size]
    omega
  unfold savedPtr active detach
  rw [erase_place (by simp only [enter_size,padded_size]; omega), erase_enter,
    erase_pad lt,erase_frame bound rfl]

theorem bodyPath (h : Ready m s (n::xs)) (room : (active m s a j).blocks.size < 2^31) :
    Exec program iteration (active m s a j) (active (detach m s n xs) s a (j+1)) := by
  have frame := env (a := a) h j
  apply Flow.withPointer (mid := active (detach m s n xs) s a j) (a := n.loc) room (nz frame)
  · refine (receiver ((frame.place ?_ _).inside h (.inl rfl))).read
      (PointerLocal.slot _ _ (frame.slot h.headSlot)) (by intro eq; cases eq)
    decide
  apply Flow.next
  · have inner := frame.place (id := nodeId) (by decide) (PointerLocal.filled nodeId nodeTy n.loc)
    have node := (inner.ready h).first
    apply (receiver (inner.inside h (.inl rfl))).write (z := .ptr (top xs)) (inner.slot h.headSlot)
    exact readMember (PointerLocal.read (nz frame) frame.self.runtime)
      node.designate node.link node.next (by intro eq; cases eq)
  erw [movedHead h]
  apply Flow.next
  · apply Exec.discard
    apply NodeAt.delete (savedNode h)
    have after := env (a := a) h.advance j
    exact PointerLocal.read (nz after) after.self.runtime
  exact Flow.endAt (released h)

end Theseus.Tests.JointPartial
