import Theseus.Library.Ring.LinkedObservers
import Theseus.Logic.SizeArithmetic

/-! The non-full branch grows the count by one. Its slot is the
only write to the caller's existing blocks. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def incrementBackName :=
  "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE15increment_back_Ev"

namespace Source

def incrementBack : Stmt :=
  .eval (.unary (info "891:9" .ulong .lvalue) "++" false (field "891:11" sizeId .ulong))

def action (fn : String) (stmts : List Stmt) : Func :=
  ⟨fn,[⟨"this",.ptr (.record ringName),false⟩],.void,.seq [.block stmts],true⟩

theorem incrementBack_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == incrementBackName) =
      some (action incrementBackName [incrementBack]) := link.function rfl

end Source

variable {p : Program} {m out : Memory} {a d : Addr} {b c : Block}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {fn : String} {g count cap : Nat}

def exitCode (fn : String) (result : Ty) (k : Code) : Code :=
  .leave :: .endCall fn result :: .barrier :: k

theorem startAction {stmts : List Stmt} (h : Receiver m a b ringName)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) = some (Source.action fn stmts))
    (hd : gather order stack = ([.ptr a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (stmts.map Instr.exec ++ exitCode fn .void k) vs (localMem a m)) := by
  refine (Method.enter_checked (arg := .none) (cls := ringName)
    (code := .seq [.block stmts]) (result := .void) (barrier := true) plain defn
    (phase _ _) h.runtime space trivial h.mostDerived h.checkCall h.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem finishAction (notMain : fn ≠ "main") :
    To p (.live (exitCode fn .void k) vs (localMem a m))
      (.live k (.unit :: vs) (Method.padded m 1)) := by
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (.unit :: vs)
    (Method.frame ringName a .none m)) ?_ rfl ?_
  · change [fallthrough fn .void (.barrier :: k) vs (Method.frame ringName a .none m)] = _
    simp [fallthrough,notMain]
    rfl
  exact Method.leave.trans (Segment.one rfl rfl)

theorem increment_back (link : Header.Linked library p) (h : Receiver m a b ringName)
    (field : ∃ f, b.fields.find? (·.id == sizeId) = some f ∧ f.binding = some d)
    (slot : Slot m d c g .ulong .live (.num count))
    (available : count < cap) (limit : cap < 2^64)
    (hd : gather order stack = ([.ptr a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i incrementBackName order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (put m d c (.num (count+1 : Nat))) 1)) := by
  obtain ⟨f,hf,fd⟩ := field
  have edit : Exec p Source.incrementBack (localMem a m)
      (localMem a (put m d c (.num (count+1 : Nat)))) := by
    unfold localMem
    rw [← Method.put_body slot]
    exact Exec.discard (Eval.size_inc (n := count)
      (h.field (arg := .none) trivial hf fd "891:11" .ulong) rfl (Method.slot slot) (by omega))
  refine (startAction h rfl (Source.incrementBack_def link) hd phase space).trans ?_
  exact (edit _ _).trans (finishAction (by decide))

end Theseus.Library.Ring
