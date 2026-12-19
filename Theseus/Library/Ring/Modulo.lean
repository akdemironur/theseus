import Theseus.Library.Ring.IndexFrame
import Theseus.Logic.SizeArithmetic

/-! The selected two-argument normalization computes an unsigned
remainder for arbitrary positive capacity. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def moduloName :=
  "_ZNK6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE10normalize_EmSt17integral_constantIbLb0EE"

namespace Source

def modulo : Expr :=
  .binary (info "833:16" .ulong) "%" (readVar "833:16" "d12" .ulong)
    (read "833:22" capacityId)

theorem modulo_def {p : Program} (link : Header.Linked library p) (tag : Addr) :
    p.funcs.find? (·.name == moduloName) =
      some ⟨moduloName,IndexFrame.params "d12" (some tag),.ulong,
        .seq [.block [.ret (some modulo)]],true⟩ := link.function rfl

end Source

theorem modulo {p : Program} {m : Memory} {a d : Addr} {b : Block} {n cap : Nat}
    {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
    (link : Header.Linked library p) (h : Receiver m a b ringName)
    (field : Word m b capacityId cap) (pos : 0 < cap)
    (tag : ∃ c, m.element d = .ok c)
    (hd : gather order stack = ([.ptr a,.num n,.loc d],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i moduloName order :: k) stack m)
      (.live k (.num (n % cap : Nat) :: vs) (Method.padded m 2)) := by
  refine IndexFrame.invoke_eval (cost := 0) (n := n) rfl
    (Source.modulo_def link d) h tag hd phase space ?_
  have eval : let mid := IndexFrame.body m a "d12" n (some d)
      Eval p Source.modulo mid (.num (n % cap : Nat)) mid :=
    Eval.binary (x := n) (y := cap)
      (IndexFrame.readIndex h.runtime (by decide) "833:16")
      (IndexFrame.readWord h (by decide) field "833:22") rfl rfl rfl (size_mod pos)
  exact eval _ _

end Theseus.Library.Ring
