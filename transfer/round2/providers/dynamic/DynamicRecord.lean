import DynamicPayload

noncomputable section
namespace Transfer.Dynamic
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
    (room : m.blocks.size + record.cost a.model x ≤ 2^31)
    {order : List Nat} {stack vs : Stack} {i : Info} {k : Code}
    (given : gather order stack = ([.ptr (site a).loc,.num x],vs))
    (ordinary : Object.Ordinary k) :
    To p (.live (.invoke i record.name order :: k) stack m)
      (.live k (.unit :: vs) (post m a x)) := by
  have root := h.access.direct
  have dispatch : Callable m shape.name (site a).loc :=
    ⟨h.runtime,root.mostDerived,root.checkCall (.inl rfl),root.recordName⟩
  change m.blocks.size + (if a.model.isNone then 4 else 2) ≤ 2^31 at room
  have space : m.blocks.size + 2 ≤ 2^31 := by split at room <;> omega
  have extra : a.model = none → m.blocks.size + 4 ≤ 2^31 := by
    intro empty
    rw [empty] at room
    exact room
  have guard : (localBody m a x).blocks[0]? = some none :=
    (Library.Method.prior (cls := shape.name) (a := (site a).loc) (arg := .val input x)
      (Array.getElem?_eq_some_iff.mp h.zero).choose).trans h.zero
  refine Definition.mutator (d := action.link link) (arg := .val input x)
    rfl rfl (of_decide_eq_true rfl) dispatch (ordinary _ _) space trivial given (stage m a x a.model)
    ?_ (before_scopes m a x) (finish m a x)
  refine choose (hit := (point a).isNone) ?_ ?_
  · apply NullTest.vacant (Pointer.valid h.lease) guard rfl (fun _ _ => rfl)
    · exact h.access.read (arg := .val input x) (localPtr := .none)
        (show input ≠ "this" from of_decide_eq_true rfl) trivial (by intro eq; cases eq)
    · exact MethodBody.nullValue rfl
  have test : (point a).isNone = a.model.isNone := by simp [point]
  rw [test]
  cases old : a.model with
  | none =>
    rw [ite_eq_left rfl,stage]
    have bound := extra old
    have free : (localBody m a x).blocks.size + 2 ≤ 2^31 := by rw [localSize]; omega
    have nz : (localBody m a x).blocks.size ≠ 0 := by rw [localSize]; omega
    refine withFresh (Fresh.declare rfl free nz (of_decide_eq_true rfl)
      (arguments m a x) (inputSlot h.runtime)) ?_
    have unchanged : dropped m (point a) = m := by simp [point,old,dropped]
    rw [receive h x,unchanged]
    refine Flow.one (Fresh.assign (liftField h.access x) (self h.access x)
      (of_decide_eq_true rfl) ?_)
    exact Fresh.read nz (liftField h.access x).cell.runtime
  | some val =>
    obtain ⟨j,y⟩ := val
    have occupied : ¬(some (j,y)).isNone = true := Bool.false_ne_true
    rw [ite_eq_right occupied,stage]
    refine braced (Flow.one ?_)
    refine choose (hit := y == x) ?_ ?_
    · refine Eval.binary (readThrough (innerCell h old x) ?_) (insideCall h.runtime) rfl rfl rfl rfl
      rw [← pointerOf old]
      exact (innerView h.access x).read (innerField h.access x).cell (by intro eq; cases eq)
    by_cases eq : y = x
    · rw [ite_eq_left (beq_iff_eq.mpr eq),ite_eq_left eq]
      refine braced (Flow.next (remove h ?_) ?_)
      · exact (nestedView h.access x).read (nestedField h.access x).cell (by intro bad; cases bad)
      rw [clear h x]
      exact Flow.one ((nestedView h.stale x).write (nestedField h.stale x).cell
        (MethodBody.nullValue rfl))
    rw [ite_eq_right (mt beq_iff_eq.mp eq),ite_eq_right eq]
    refine braced ?_
    rw [atCell h old x]
    refine Flow.one (writeThrough (nestedCell h old x) ?_ (nestedInput h.runtime))
    rw [← pointerOf old]
    exact (nestedView h.access x).read (nestedField h.access x).cell (by intro bad; cases bad)

end Transfer.Dynamic
