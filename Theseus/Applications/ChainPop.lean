import Theseus.Applications.ChainClear
import Theseus.Framework.GuardedLocal
import Theseus.Framework.Projection

/-! The output reference and temporary pointer are projected from the
    linked declaration. The update precedes advancing the head and
    disposing the old node. -/
namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed

def popDecl := cpp_select% (definition library popName)
abbrev refId := (cpp_select% (Part.formal popDecl.fn 1)).id
abbrev itemId := (cpp_select% (Part.binding (cpp_select% (Part.statement popDecl.fn.body 1)))).1.id

variable {m : Memory} {s : Site} {n : Node} {xs : List Node} {a : Addr}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {args vs : Stack}
  {g : Nat} {b : Block} {v : Value}

abbrev refFrame (m : Memory) (s : Site) (a : Addr) :=
  Method.frame cls s.loc (.ref refId a) m

abbrev withNode (m : Memory) (s : Site) (a : Addr) (n : Node) :=
  savedPtr (refFrame m s a) itemId nodeTy n.loc

theorem insideRef (h : Ready m s xs) : Environment m (refFrame m s a) s :=
  Environment.frame h (show refId ≠ "this" by decide)

theorem insideItem (h : Ready m s (n::xs)) : Environment m (withNode m s a n) s :=
  (insideRef h).place (by decide) _

theorem refName : (withNode m s a n).lookup refId = .ok (.loc a) := by
  simp [withNode,savedPtr,refFrame,PointerLocal.place,Method.frame,Method.scope,
    Method.Arg.names,Memory.lookup,List.findSome?,List.lookup]
  rfl

theorem writeBelow (slot : Slot m d b g t .live v) :
    put (withNode m s a n) d b w = withNode (put m d b w) s a n := by
  have lift : Slot (refFrame m s a) d b g t .live v :=
    slot.transport (Method.prior (arg := .ref refId a) (a := s.loc) (cls := cls)
      (Array.getElem?_eq_some_iff.mp slot.present).choose) slot.runtime
  unfold withNode savedPtr refFrame
  rw [PointerLocal.commute _ _ _ lift,put_frame slot]

theorem releaseBelow (h : Ready m s (n::xs)) :
    erase (withNode (IntList.advance m s n xs) s a n) n =
    withNode (detach m s n xs) s a n := by
  have bound := h.held.layout.bound
  unfold withNode savedPtr refFrame detach
  rw [erase_place (by simp only [frame_size,Method.Arg.cost]; omega),erase_frame bound rfl]

theorem noItem (link : Header.Linked library p) (h : Ready m s []) (guard : IntList.Guarded m)
    (given : gather order args = ([.ptr s.loc,.loc a],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 ≤ 2^31) (valid : ∃ bb, m.element a = .ok bb) :
    To p (.live (.invoke i popName order :: k) args m)
      (.live k (boolean false :: vs) (Method.padded m 1)) := by
  apply Definition.localReturn (d := popDecl.link link) (arg := .ref refId a) (n := 0)
    rfl rfl (callable h (.inl rfl)) rfl valid dispatch space given
  apply Framework.Guarded.early _ Eval.lit rfl
  have env := (insideRef (a := a) h).enter
  have ctx := env.inside h (.inl rfl)
  apply NullTest.vacant (base (env.ready h).chain) (env.guard guard) rfl (fun _ _ => rfl)
  · exact (receiver ctx).read ctx.head (by intro eq; cases eq)
  · exact Eval.cast Eval.lit (by decide) rfl

theorem takeItem (link : Header.Linked library p) (h : Ready m s (n::xs))
    (guard : IntList.Guarded m) (given : gather order args = ([.ptr s.loc,.loc a],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 2 ≤ 2^31) (slot : Slot m a b g .int .live v)
    (away : ¬footprint s (n::xs) a.block) :
    To p (.live (.invoke i popName order :: k) args m)
      (.live k (boolean true :: vs) (popped (put m a b (.num n.value)) s n xs)) := by
  apply Definition.localReturn (d := popDecl.link link) (arg := .ref refId a) (n := 1)
    rfl rfl (callable h (.inl rfl)) rfl ⟨b,slot.element⟩ dispatch (by omega) given
  have env := insideRef (a := a) h
  apply Framework.Guarded.allow
  · have ctx := env.enter.inside h (.inl rfl)
    apply NullTest.vacant (base (env.enter.ready h).chain) (env.enter.guard guard) rfl (fun _ _ => rfl)
    · exact (receiver ctx).read ctx.head (by intro eq; cases eq)
    · exact Eval.cast Eval.lit (by decide) rfl
  apply Framework.Guarded.step (mid := withNode m s a n)
  · apply PointerLocal.declare (by simp only [frame_size,Method.Arg.cost]; omega) (nz env)
    refine (receiver ((env.place ?_ _).inside h (.inl rfl))).read
      (PointerLocal.slot _ _ (env.slot h.headSlot)) (by intro eq; cases eq)
    decide
  have cur := insideItem (a := a) h
  apply Framework.Guarded.step
  · apply Exec.discard
    refine eval_assign ?_ (Eval.var refName) (cur.slot slot) (v := .num n.value)
    have node := (cur.ready h).first
    exact readMember (PointerLocal.read (nz env) env.self.runtime)
      node.designate (by simp only [Memory.member,node.recordAt]; rfl) node.data (by intro eq; cases eq)
  erw [writeBelow slot]
  have copy := h.output (b := b) away (.num n.value)
  have frame := insideRef (a := a) copy
  have inner := insideItem (a := a) copy
  apply Framework.Guarded.step
  · have node := (inner.ready copy).first
    apply (receiver (inner.inside copy (.inl rfl))).write (z := .ptr (top xs)) (inner.slot copy.headSlot)
    exact readMember (PointerLocal.read (nz frame) frame.self.runtime)
      node.designate node.link node.next (by intro eq; cases eq)
  erw [writeBelow copy.headSlot]
  have after := insideRef (a := a) copy.advance
  have localNode := after.place (id := itemId) (by decide) (PointerLocal.filled itemId nodeTy n.loc)
  have held := copy.held.transport (fun _ own =>
    localNode.prior _ (Nat.lt_of_le_of_lt own.2 copy.held.layout.bound)) localNode.self.runtime
  apply Framework.Guarded.step
  · exact Exec.discard (held.delete (PointerLocal.read (nz after) after.self.runtime))
  erw [releaseBelow copy]
  exact Framework.Guarded.pointerReturn Eval.lit

end Theseus.Applications.Nodes
