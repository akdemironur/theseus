import Theseus.Library.Unique.AssignmentEffect
import Theseus.Library.Comparison
import Theseus.Logic.ManyRules

/-! Test the address of the reference parameter against the receiver.
The two operands are evaluated in both orders. Neither address points
one past a complete object. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {m : Memory} {s d : Site} {p : Program} {q r : Point}
  {i : Info} {k : Code} {vs : Stack} {order : List Nat} {stack : Stack}

theorem Layout.root (l : Layout m s) : Root m s.root ty :=
  ⟨_,l.header,rfl,rfl,rfl,Nat.zero_lt_one⟩

theorem Ready.local_ready {a : Site} {arg : Method.Arg} (h : Ready m s q) :
    Ready (localMem a arg m) s q :=
  h.transport (Method.runtime h.runtime) (fun _ lt _ => Method.prior lt)

theorem Ready.enter (h : Ready m s q) : Ready m.enter s q :=
  h.transport (out := m.enter)
    (by simpa [Memory.enter,Memory.constantFloor,List.findSome?] using h.runtime)
    (fun _ _ _ => rfl)

def moved (d : Site) := Method.Arg.record "d3" cls d.loc

theorem different (dst : Ready m s q) (src : Ready m d r) :
    Eval p Source.different (localMem s (moved d) m) (boolean (s.root != d.root))
      (localMem s (moved d) m) := by
  have left := dst.local_ready (a := s) (arg := moved d)
  have right := src.local_ready (a := s) (arg := moved d)
  have receiver := (dst.inside (arg := moved d) (by change "d3" ≠ "this"; decide)).receiver
  exact left.layout.root.eval_ne right.layout.root rfl (fun _ _ => rfl) (receiver.self "12:9")
    (Object.addressOf (Eval.var Method.record) right.layout.address)

/-- A direct member receiver stays first. A single explicit argument
therefore has a unique position even when evaluation changes the store. -/
theorem method_one {fn : String} {self arg : Expr} (method : isMethod p fn = true) :
    To p (.live (.eval (.call i fn [self,arg]) :: k) vs m)
      (.live (.eval self :: .eval arg :: .invoke i fn [0,1] :: k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | call => exact .refl
  | callOrder _ order =>
    have mem := (mem_orders_iff (pin := isMethod p fn)).mpr order
    rw [method] at mem
    change _ ∈ [[(self,0),(arg,1)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .refl

theorem assign_start (link : Header.Linked library p) (dst : Ready m s q)
    (src : Ready m d r) (hd : gather order stack = ([.ptr s.loc,.loc d.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live (.eval Source.different :: .choose Source.different.info
        [.exec (.block [.eval Source.transfer])] [.exec .skip] ::
        .exec (.ret (some Source.result)) :: exitCode assignName ty k) vs
        (localMem s (moved d) m)) := by
  refine (start (arg := moved d) (ss := Source.assignBody) (result := ty)
    dst rfl (Source.assign_def link) hd (phase _ _) space ⟨_,src.layout.element⟩).trans ?_
  exact Segment.one rfl rfl

theorem self_result (h : Ready m s q) :
    Eval p Source.result (localMem s (moved d) m) (.loc s.loc) (localMem s (moved d) m) := by
  have self := h.inside (arg := moved d) (by change "d3" ≠ "this"; decide)
  exact Eval.dereference (self.receiver.self _) self.active.designate

theorem assign_self (link : Header.Linked library p) (dst : Ready m s q)
    (hd : gather order stack = ([.ptr s.loc,.loc s.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded m 1)) := by
  refine (assign_start link dst dst hd phase space).trans ?_
  have guard := different (p := p) dst dst
  simp only [bne_self_eq_false] at guard
  refine (guard _ _).trans ((To.choose (b := false) rfl).trans ?_)
  exact (Exec.skip _ _).trans ((Arguments.ret (self_result dst)).trans finish)

end Theseus.Library.Unique
