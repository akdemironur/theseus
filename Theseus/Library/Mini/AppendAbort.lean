import Theseus.Library.Mini.AppendCharge
import Theseus.Library.MethodExit

/-! A failed append installs the exception after all temporary holes.
Allocation failure keeps both credits. Copy failure keeps the allocation
debit. In both cases the entire original vector remains readable. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m out : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code} {d : Nat}

theorem Ready.replan (h : Ready m s q) (plan : PlanLayout out q.plan)
    (keep : ∀ j, q.owns s j → Kept m out j) : Ready out s q := by
  have rt := plan.direct.runtime
  refine Ready.build (h.vector.transport (fun j hit => keep j (.inl hit)) rt) plan ?_
    (fun x hx => (h.items x hx).transport
      (fun j hit => keep j (.inr (.inr ⟨x,hx,hit⟩))) rt)
    h.layout.legal h.layout.external h.layout.distinct
  have saved : q.cap ≠ 0 → out.blocks[q.table]? = m.blocks[q.table]? := by
    intro nz
    have hit : q.owns s q.table := .inr (.inl ⟨nz,rfl⟩)
    exact keep _ hit (h.present (.inl hit))
  have table := h.table
  rcases q with ⟨r,j,xs,cap⟩
  cases table with
  | zero => exact .zero
  | live t => exact Backing.transport (.live t) (saved (Nat.ne_of_gt t.positive)) rt

namespace Append
open Theseus.Library.Dynamic Dynamic.Rollback

def unwind (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State)
    (b : Budget) (d : Nat) (code : Int) (k : Code) (vs : Stack) :=
  ∃ out, To p start (.live (.propagate (Catch.object out.blocks.size) :: k) vs
      (install out (errorBlock code))) ∧
    Changes m out d q.plan.owns ∧ Ready out s q ∧ PlanAt out q.plan b

theorem abort {rest : Code} {start : Theseus.State} {code : Int} (h : Ready m s q)
    (plan : PlanAt out q.plan b) (c : Changes (localAt m s src) out d q.plan.owns)
    (next : nextUnwind (Catch.object out.blocks.size) rest = .cleanup [.leave] (.endCall appendName .void :: k))
    (run : To p start (.live (.propagate (Catch.object out.blocks.size) :: rest) vs
      (install out (errorBlock code)))) :
    unwind p start m s q b (d+1) code k vs := by
  have free : ¬q.plan.owns m.blocks.size := fun own => h.outside (.inr own)
  obtain ⟨frame,change⟩ := Method.Returning.changed c rfl free
  obtain ⟨live,eq⟩ := frame.install (errorBlock code)
  have after := plan.restore h.runtime free
  refine ⟨Method.restored m out,?_,change,
    h.replan after.layout (fun _ hit lt => change.same _ lt (h.layout.external _ hit)),after⟩
  have size : (Method.restored m out).blocks.size = out.blocks.size := by simp [Method.restored]
  rw [size,← eq]
  exact run.trans (live.unwind next)

theorem denied (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (zero : b.allocations = 0) (room : m.blocks.size + 3 ≤ 2^31)
    (safe : escapesCleanup (Catch.object (m.blocks.size+2)) k = false) :
    unwind p (.live (.invoke i appendName order :: k) stack m) m s q b 2 71 k vs := by
  have current : PlanAt (localAt m s src) q.plan b :=
    plan.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.runtime)
  refine abort (rest := tail k) (src := src) (d := 1) h current.padded (Changes.holes _ _ _) rfl ?_
  refine (check link h plan borrow hd ordinary (by omega)).trans ?_
  have thrown := Charge.exception .allocation (i := Source.info "58:5" .void) (order := [0])
    (vs := vs) (k := tail k) (stack := .ptr q.plan.loc :: vs) link current zero rfl
    (ordinary _ _) (by rw [size]; exact room) (by rw [size]; exact safe)

  have eq : (Method.padded (localAt m s src) 1).blocks.size = (localAt m s src).blocks.size+1 :=
    Object.holes_size _ _
  rw [eq]
  exact thrown

end Append
end Theseus.Library.Mini
