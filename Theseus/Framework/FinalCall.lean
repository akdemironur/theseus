import Theseus.Framework.MethodBlock
import Theseus.Library.OneField

/-! A nonthrowing destructor that calls a single method on its receiver.
    Dispatch proceeds under the pending destruction of this object.
    The method may change storage and consume automatic slots. -/
namespace Theseus.Framework
open Logic Library Library.Method

def reclaimTail (s : OneField.Site) (name : String) (k : Code) : Code :=
  .drop :: .leave :: .endCall name .void :: .barrier :: OneField.tail s k

theorem Definition.finalCall {p : Program} {d : Definition p} {m out : Memory}
    {s : OneField.Site} {k : Code} {vs : Stack} {fn : String} {i : Info} {e : Expr}
    {cost : Nat}
    (shape : d.fn = ⟨d.key,[⟨"this",.ptr (.record s.cls),false⟩],.void,
      .seq [.block [.eval (.call i fn [e])]],true⟩)
    (named : d.key.isEmpty = false) (notMain : d.key ≠ "main") (nz : s.root ≠ 0)
    (header : m.blocks[s.root]? = some (some (s.header .live)))
    (runtime : m.constantFloor = none) (room : m.blocks.size + 1 ≤ 2^31)
    (receiver : Eval p e (body s.cls s.loc .none (OneField.ending m s)) (.ptr s.loc)
      (body s.cls s.loc .none (OneField.ending m s)))
    (method : To p (.live (.invoke i fn [0] :: reclaimTail s d.key k) (.ptr s.loc :: vs)
        (body s.cls s.loc .none (OneField.ending m s)))
      (.live (reclaimTail s d.key k) (.unit :: vs)
        (padded (frame s.cls s.loc .none out) cost).enter)) :
    Segment p (.live (.destroy d.key (.loc s.loc) :: k) vs m)
      (.live (.destroyMembers (.loc s.loc) :: .barrier :: k) vs (padded out (cost+1)))
      [.entered ⟨s.loc,0,d.key⟩] := by
  have found := d.found
  rw [shape] at found
  refine (OneField.enter (s := s) found named nz header runtime room).trans (w := []) ?_
  refine Arguments.seq.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval (.call i fn [e]) :: reclaimTail s d.key k) vs
    (body s.cls s.loc .none (OneField.ending m s))) rfl rfl ?_
  refine Arguments.call1.trans ((receiver _ _).trans (method.trans ?_))
  refine To.step (u := .live (.leave :: .endCall d.key .void :: .barrier :: OneField.tail s k)
    vs (padded (frame s.cls s.loc .none out) cost).enter) rfl rfl ?_
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: OneField.tail s k) (.unit :: vs)
    (padded (frame s.cls s.loc .none out) cost)) ?_ rfl ?_
  · change [fallthrough d.key .void _ _ _] = _
    simp [fallthrough,notMain]
    rfl
  exact (leave_padded rfl cost).trans ((Segment.one rfl rfl).trans (Segment.one rfl rfl))

end Theseus.Framework
