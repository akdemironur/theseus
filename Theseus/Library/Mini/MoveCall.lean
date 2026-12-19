import Theseus.Library.Mini.MoveBody
import Theseus.Library.ReferenceExit
import Theseus.Library.Comparison

/-! Compare complete-object pointers in both evaluation orders. A
self-move skips all writes and still returns the original reference. -/
namespace Theseus.Library.Mini.Transfer
open Logic Logic.Indexed

def arg (t : Site) := Method.Arg.record "d24" cls t.loc
abbrev localAt (m : Memory) (s t : Site) := localMem s (arg t) m
def result (k : Code) : Code :=
  .exec Source.vectorReturn :: .leave :: .endCall assignName ty :: .barrier :: k

variable {m out : Memory} {s t : Site} {q r : State} {b : Budget}
  {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}

theorem roots (h : Ready m s q) : Root m s.root ty :=
  ⟨_,h.layout.vector.direct.present,rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem context (h : Ready m s q) : Context (localAt m s t) s q := by
  have positive := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
  exact ⟨m.blocks.size,rfl,by omega,h.outside,
    by simp [localAt,localMem,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩

theorem readSelf (h : Inside m s q) (pos : String) :
    Eval p (Source.readVar pos "this" (.ptr ty)) m (.ptr s.loc) m := by
  obtain ⟨_,look,load⟩ := h.receiver
  exact Eval.cast (Eval.var look) (by decide) load

theorem start (link : Header.Linked library p) (target : Ready m s q)
    (donor : Ready m t r) (hd : gather order stack = ([.ptr s.loc,.loc t.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.choose Source.compare.info [.exec (.block Source.assignSteps)] [.exec .skip] ::
        result k) (boolean (s.root != t.root) :: vs) (localAt m s t)) := by
  have dst := target.layout.vector.direct
  have enter := Method.enter_checked (barrier := true) (i := i) (arg := arg t) (cls := cls) (code := Source.assign.body)
    (result := ty) rfl (Source.assign_def link) (ordinary _ _) target.runtime space
    ⟨_,donor.layout.vector.direct.element⟩ dst.mostDerived (dst.checkCall (.inl rfl)) dst.recordName hd
  have left : Ready (localAt m s t) s q := target.body
  have right : Ready (localAt m s t) t r :=
    donor.extend (fun _ lt => Method.prior lt) (Method.runtime target.runtime)
  have look : (localAt m s t).lookup "d24" = .ok (.loc t.loc) := rfl
  have guard : Eval p Source.compare (localAt m s t) (boolean (s.root != t.root)) (localAt m s t) :=
    (roots left).eval_ne (roots right) rfl (fun _ _ => rfl)
      (readSelf ((context target).inside left.vector) "89:9")
      (Object.addressOf (Eval.var look) right.layout.vector.direct.address)
  refine enter.trans (Arguments.seq.trans (Arguments.block.trans ?_))
  refine To.step (u := .live (.eval Source.compare :: .choose Source.compare.info
    [.exec (.block Source.assignSteps)] [.exec .skip] :: result k) vs (localAt m s t)) rfl rfl ?_
  exact guard _ _

theorem finish (target : Ready m s q) (after : Ready out s r)
    (h : Method.Returning m out cls s.loc (arg t)) :
    To p (.live (result k) vs out) (.live k (.loc s.loc :: vs) (Method.restored m out)) := by
  have look : out.lookup "this" = .ok (.loc ⟨m.blocks.size,0⟩) := by
    simp only [Memory.lookup,h.scopes];rfl
  have load : out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr s.loc) := by
    have lt := (Array.getElem?_eq_some_iff.mp target.layout.vector.direct.present).choose
    have nz : m.blocks.size ≠ 0 := by omega
    simp only [Memory.load,Memory.element,Memory.storageAt,nz,h.receiver,↓reduceIte]
    rfl
  have inside : Inside out s r := ⟨after.vector,_,look,load⟩
  exact h.returnValue (Eval.dereference (readSelf inside "100:13") after.layout.vector.direct.designate)

theorem self (link : Header.Linked library p) (target : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs))
    (ordinary : Object.Ordinary k) (space : m.blocks.size+1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded m 1)) := by
  have enter := start (i := i) link target target hd ordinary space
  rw [bne_self_eq_false] at enter
  refine enter.trans ((To.choose (b := false) rfl).trans ((Exec.skip _ _).trans ?_))
  have inside : Ready (localAt m s s) s q := target.body
  let cur := localAt m s s
  have h : Method.Returning m cur cls s.loc (arg s) :=
    ⟨rfl,rfl,by simp [cur,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩
  have back : Method.restored m cur = Method.padded m 1 := by
    simp [Method.restored,cur,Method.frame,Method.Arg.attach,arg,Memory.enter,
      Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]
  rw [← back]
  exact finish target inside h

end Theseus.Library.Mini.Transfer
