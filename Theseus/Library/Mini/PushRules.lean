import Theseus.Library.Mini.PushGrowth
import Theseus.Library.Mini.PushAvailable

/-! Proof of the linked push_back method for arbitrary capacity and
initial credits. In particular the source may be an existing element
whose identity becomes invalid when the new storage is published. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed Iris

variable {p : Program} {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} {γ : GName}

theorem growth (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (legal : b.Legal) (guarded : m.blocks[0]? = some none) (input : Append.Input Tracked.Members m s q x)
    (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs)) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+26 ≤ 2^31) (full : ¬q.size < q.cap) (le : q.size < limit) :
    Rule γ p (.live (.invoke i pushName order :: k) stack m) m (usingPlan concrete concretePlan γ s q b)
      k vs (Grow.post concrete concretePlan γ m s q b (next q) (some x) 2) := by
  let a := localSite m s x
  let n := next q
  let inner := table m s x n
  have rt : a.before.constantFloor = none := (h.body (arg := arg x)).runtime
  have f : Wrapper.Frame m inner := frame (b := a.liveInt n) h
  have active : Inside inner s q := view (b := a.liveInt n) h
  have borrow := (Append.read_source h input).1
  obtain ⟨_,root,_⟩ := (borrow.transport (fun _ _ => f.prior _) f.runtime).root
  have look : inner.lookup "d26" = .ok (.loc x.loc) := rfl
  obtain ⟨lo,hi⟩ := grow_bounds le
  have enough : q.size < next q := lo
  refine Wrapper.call (i := Source.info "118:5" .void) (rest := tail k)
    (a := Source.addr "118:5" ty (Source.self "118:5")) (x := Source.readVar "118:19" "d27")
    (y := Source.addr "118:25" trackedTy (Source.pushArg "118:26")) link h plan legal guarded input
    (by omega) hi (by change q.size+1 ≤ _; exact enough) room f
    (prepare link h borrow hd ordinary (by omega) full le)
    (Object.addressOf (active.self _) active.vector.layout.direct.address)
    (Automatic.Site.readInt (s := a) nonzero rt)
    (Object.addressOf (Eval.var look) root.address)
    (fun u v => ordinary u v) (fun j => safe j) cleanup

theorem implementation (link : Header.Linked library p) :
    Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b src k vs live valid legal guarded input ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (m := m) (s := s) (q := q) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  unfold post
  split
  · exact available link h plan legal input hd ordinary safe (by omega) (by assumption)
  rename_i full
  split
  · exact excessive link h plan (Append.read_source h input).1 hd ordinary safe (by omega) (by assumption)
  have := h.layout.legal.space
  have := h.layout.legal.limit
  exact growth link h plan legal guarded input hd ordinary safe room full (by omega)

end Theseus.Library.Mini.Push
