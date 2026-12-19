import Theseus.Library.Mini.Access
import Theseus.Library.Mini.View
import Theseus.Logic.Observer

/-! The three read-only methods are linked to their independently
imported bodies. Each rule preserves all caller resources, including
any framed permissions for the same plan or an unrelated vector. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {q : State} {arg : Method.Arg}
  {p : Program} {i : Nat} {x : Item} {fn : String} {v : Value}

theorem lift_getter
    (run : ∀ {m}, Ready m s q → Method.Observation p m s.loc fn arg v) :
    Getter p concrete s q fn arg.values v arg.cost := by
  intro X
  refine Indexed.Method.observer (ready := fun m => Ready m s q) X
    (fun l => Layout.runtime l)
    (fun l step => Layout.extend l (fun j lt => step.same j lt id) (step.runtime (Layout.runtime l)))
    ?_ ?_
  · intro γ m live
    change heap γ m ∗ representation γ s q ∗ X γ ⊢ ⌜Ready m s q⌝
    iintro ⟨H,V,-⟩
    iapply representation.read (s := s) (q := q) (m := m) (phase := .live) live $$ [$H $V]
  · intro m i ord stack vs k _ ready
    exact run ready i ord stack vs k

variable (link : Header.Linked library p)
include link

theorem size (h : Ready m s q) : Method.Observation p m s.loc sizeName .none (.num q.size) := by
  refine Method.observe (result := .int) (e := Source.load "103:38" Source.count)
    h.layout.vector.direct (.inl rfl) trivial rfl (Source.size_def link) ?_
  exact (h.vector.inside (arg := .none) trivial).loadCount _

theorem capacity (h : Ready m s q) :
    Method.Observation p m s.loc capacityName .none (.num q.cap) := by
  refine Method.observe (result := .int) (e := Source.load "104:42" Source.capacity)
    h.layout.vector.direct (.inl rfl) trivial rfl (Source.capacity_def link) ?_
  exact (h.vector.inside (arg := .none) trivial).loadCapacity _

theorem access (h : Ready m s q) (borrow : q.Borrow i x) :
    Method.Observation p m s.loc atName (.val "d25" i) (.loc x.loc) := by
  refine Method.observe (result := trackedTy) (e := Source.atResult)
    h.layout.vector.direct (.inl rfl) trivial rfl (Source.access_def link) ?_
  let arg := Method.Arg.val "d25" i
  have inside := h.vector.inside (arg := arg) (by change "d25" ≠ "this"; decide)
  have body := h.body (arg := arg)
  exact body.table.at_result borrow (inside.loadData _) (Method.val h.runtime)
    (body.items _ borrow.mem).layout.direct.designate

theorem observers : Observers p concrete where
  size := lift_getter (arg := .none) (size link)
  capacity := lift_getter (arg := .none) (capacity link)
  access := fun {_s _q i _x} borrow => lift_getter (arg := .val "d25" i) (fun h => access link h borrow)

end Theseus.Library.Mini
