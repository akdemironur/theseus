import TicketAct

noncomputable section
namespace Transfer.Ticket
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {a : Item} {x : Int}

theorem withFresh {id : String} {init : Expr} {ss : List Stmt} {out : Memory}
    (decl : Exec p (.seq [.decl ⟨id,.ptr .int,false⟩ init]) m.enter (Fresh.memory m id x))
    (tail : Flow p ss (Fresh.memory m id x) (Fresh.memory out id x)) :
    Exec p (.block (.seq [.decl ⟨id,.ptr .int,false⟩ init] :: ss)) m
      (Fresh.pushed (padded out 1) x) :=
  Flow.block (Flow.next decl tail) (fun _ _ => Fresh.endLocal)

theorem invoke (link : Header.Linked library p) (h : Ready m a)
    (room : m.blocks.size + exchange.cost a.model x ≤ 2^31)
    {order : List Nat} {stack vs : Stack} {i : Info} {k : Code}
    (given : gather order stack = ([.ptr (site a).loc,.num x],vs))
    (ordinary : Object.Ordinary k) :
    To p (.live (.invoke i exchange.name order :: k) stack m)
      (.live k (.unit :: vs) (post m a x)) := by
  have root := h.access.direct
  have dispatch : Callable m shape.name (site a).loc :=
    ⟨h.runtime,root.mostDerived,root.checkCall (.inl rfl),root.recordName⟩
  change m.blocks.size + (if x > 0 then 4 else 2) ≤ 2^31 at room
  have space : m.blocks.size + 2 ≤ 2^31 := by split at room <;> omega
  refine Definition.mutator (d := action.link link) (arg := .val input x)
    rfl rfl (of_decide_eq_true rfl) dispatch (ordinary _ _) space trivial given (beforeEnd m a x)
    ?_ (before_scopes m a x) (finish m a x)
  refine choose (hit := decide (x > 0)) ?_ ?_
  · exact Eval.binary (Library.Method.val h.runtime) Eval.lit rfl rfl rfl rfl
  by_cases positive : x > 0
  · rw [decide_eq_true positive,ite_eq_left rfl,beforeEnd,ite_eq_left positive]
    rw [ite_eq_left positive] at room
    have free : (localBody m a x).blocks.size + 2 ≤ 2^31 := by rw [localSize]; omega
    have nz : (localBody m a x).blocks.size ≠ 0 := by rw [localSize]; omega
    refine withFresh (Fresh.declare rfl free nz (of_decide_eq_true rfl)
      (arguments m a x) (inputSlot h.runtime)) ?_
    refine Flow.next (renew h ?_) ?_
    · exact (Fresh.project (liftField h.access x) (self h.access x)
        (of_decide_eq_true rfl)).read (Fresh.slot (liftField h.access x).cell) (by intro eq; cases eq)
    rw [receive h x]
    refine Flow.one (Fresh.assign (liftField h.stale x) (self h.stale x)
      (of_decide_eq_true rfl) ?_)
    exact Fresh.read (by rw [localSize]; omega) (liftField h.stale x).cell.runtime
  rw [decide_eq_false positive,ite_eq_right (by decide),beforeEnd,ite_eq_right positive]
  refine braced (Flow.one ?_)
  refine choose (hit := x == 0) ?_ ?_
  · exact Eval.binary (insideCall h.runtime) Eval.lit rfl rfl rfl rfl
  by_cases zero : x = 0
  · rw [ite_eq_left (beq_iff_eq.mpr zero),ite_eq_left zero]
    refine braced (Flow.next (remove h ?_) ?_)
    · exact (nestedView h.access x).read (nestedField h.access x).cell (by intro eq; cases eq)
    rw [clear h x]
    exact Flow.one ((nestedView h.stale x).write (nestedField h.stale x).cell
      (MethodBody.nullValue rfl))
  rw [ite_eq_right (mt beq_iff_eq.mp zero),ite_eq_right zero]
  exact Exec.skip

end Transfer.Ticket
