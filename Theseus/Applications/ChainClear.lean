import Theseus.Framework.SelectionMode
import Theseus.Applications.ChainLaw
import Theseus.Library.IntList.Library

namespace Theseus.Applications.Nodes
open Framework Library Library.IntList Logic Logic.Indexed
variable {m : Memory} {s : Site} {xs : List Node} {phase : Phase}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {args vs : Stack}

def clearDecl := cpp_select% (definition library clearName)

def Pending (s : Site) (phase : Phase) (last : Memory) (cap : Nat)
    (xs : List Node) (cur : Memory) :=
  ∃ m count, cur = shell m s count ∧ Ready m s xs phase ∧ Guarded m ∧
    m.blocks.size + 1 + cap ≤ 2^31 ∧ count + xs.length = cap ∧ drain m s xs = last

theorem clearPath (link : Header.Linked library p) (h : Ready m s xs phase)
    (ok : phase = .live ∨ phase = .destroying) (g : Guarded m)
    (gathered : gather order args = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (space : m.blocks.size + 1 + xs.length ≤ 2^31) :
    To p (.live (.invoke i clearName order :: k) args m)
      (.live k (.unit :: vs) (cleared m s xs)) := by
  apply Definition.voidMethod (d := clearDecl.link link)
    rfl rfl (show clearName ≠ "main" by decide) (callable h ok) dispatch (by omega) gathered
  apply Flow.one
  apply While.consume (xs := xs) (Pending s phase (drain m s xs) xs.length)
  · exact ⟨m,0,rfl,h,g,space,Nat.zero_add _,rfl⟩
  · rintro ys _ ⟨u,r,rfl,ready,valid,_⟩
    have frame := exposed ready r
    have cur := frame.inside ready ok
    apply NullTest.nonempty (base (frame.ready ready).chain) (frame.guard valid) rfl (fun _ _ => rfl)
    · exact (receiver cur).read cur.head (by intro eq; cases eq)
    · exact Eval.cast Eval.lit (by decide) rfl
  · rintro node ys _ ⟨u,r,rfl,ready,valid,limit,cost,eq⟩
    refine ⟨shell (detach u s node ys) s (r+1),
      ⟨_,_,rfl,ready.detach,ready.detach_guard valid,by simpa using limit,
        by simp at cost; omega,eq⟩,?_⟩
    have frame := exposed ready r
    apply Flow.withPointer (mid := shell (detach u s node ys) s r) (a := node.loc)
      (by simp only [shell,enter_size,padded_size,frame_size,Method.Arg.cost]; simp at cost; omega)
      (nz frame)
    · refine (receiver ((frame.place ?_ _).inside ready ok)).read
        (PointerLocal.slot _ _ (frame.slot ready.headSlot)) (by intro eq; cases eq)
      decide
    apply Flow.next
    · refine (receiver ((frame.place ?_ _).inside ready ok)).write (z := .ptr (top ys))
        (PointerLocal.slot _ _ (frame.slot ready.headSlot)) ?_
      · decide
      apply readMember (PointerLocal.read (nz frame) frame.self.runtime)
      · refine (saved (count := r) ready ok ?_).2.designate; decide
      · refine (saved (count := r) ready ok ?_).2.link; decide
      · refine (saved (count := r) ready ok ?_).2.next; decide
      · intro eq; cases eq
    erw [moved ready]
    apply Flow.next
    · apply Exec.discard
      apply NodeAt.delete (reach ready r _)
      exact PointerLocal.read (nz (exposed ready.advance r)) (exposed ready.advance r).self.runtime
    exact Flow.endAt (freed ready)
  · rintro _ ⟨u,r,rfl,_,_,_,cost,eq⟩
    simp only [List.length_nil,Nat.add_zero] at cost
    change u = drain m s xs at eq
    rw [eq,cost]
    rfl

def emptyDecl := cpp_select% (definition library emptyName)

theorem emptyPath (linked : Header.Linked library p) (ready : Ready m s xs)
    (guard : Guarded m) (given : gather order args = ([.ptr s.loc],vs))
    (dispatch : dispatchPhase m (.loc s.loc) k = .loc s.loc)
    (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i emptyName order :: k) args m)
      (.live k (boolean xs.isEmpty :: vs) (Method.padded m 1)) := by
  apply Definition.observe (d := emptyDecl.link linked) rfl rfl (callable ready (.inl rfl))
    dispatch room given
  have frame := exposed ready 0
  have cur := frame.inside ready (.inl rfl)
  apply NullTest.vacant (base (frame.ready ready).chain) (frame.guard guard) rfl (fun _ _ => rfl)
  · exact (receiver cur).read cur.head (by intro eq; cases eq)
  · exact Eval.cast Eval.lit (by decide) rfl

end Theseus.Applications.Nodes
