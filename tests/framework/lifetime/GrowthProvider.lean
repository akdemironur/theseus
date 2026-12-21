import GrowthActive
import Theseus.Library.Mini.Implementation

/-! Lift the checked growth cut through the caller's real pushes
    and reservations. Keep the existing argument and receiver proofs,
    plus the existing move-reservation, local and observer contracts. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {start : Theseus.State} {m inner : Memory} {s : Site} {q : Mini.State}
  {n : Nat} {last : Option Item} {b : Budget} {k rest : Code} {vs stack : Stack}
  {i : Info} {a x y : Expr} {γ : GName} {order : List Nat}

open Wrapper in
theorem inWrapper (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
    (src : Grow.Input Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ limit)
    (space : Grow.count q last ≤ n) (room : m.blocks.size+9*q.size+26 ≤ 2^31)
    (f : Wrapper.Frame m inner)
    (prepare : To p start (.live (.eval (.call i growName [a,x,y]) :: .drop :: rest) vs inner))
    (self : Eval p a inner (.ptr s.loc) inner)
    (cap : Eval p x inner (.num n) inner) (ptr : Eval p y inner (.ptr (Grow.arg last)) inner)
    (ordinary : Object.Ordinary (.drop :: rest))
    (safe : ∀ j, escapesCleanup (Catch.object j) (.drop :: rest) = false)
    (exit : Cleanup p m inner rest k vs) :
    Rule γ p start m (Own s q b γ) k vs (Grow.post concrete concretePlan γ m s q b n last 2) := by
  have ready := h.extend f.prior f.runtime
  have credits := plan.transport (fun _ _ => f.prior _) f.runtime
  have zero := (f.prior _ (Array.getElem?_eq_some_iff.mp guarded).choose).trans guarded
  have hd : gather [0,1,2] (.ptr (Grow.arg last) :: .num n :: .ptr s.loc :: vs) =
      ([.ptr s.loc,.num n,.ptr (Grow.arg last)],vs) := rfl
  have sz := f.size
  obtain ⟨e,out,w,rights,reply,cut⟩ := execute (i:=i) link ready credits legal zero
    (f.input src) pos le space hd ordinary safe (by omega)
  have call := (cut γ).path
  unfold input Framework.LifetimeComposition.Port.state at call
  have whole := prepare.trans (Segment.call3 call (by intro eq; cases e <;> cases eq) self cap ptr)
  clear cut call
  cases reply with
  | table refused step old same =>
    obtain ⟨intact,adjust,before⟩ := f.rollback h step old
    have run := whole.follow (exit.unwind intact)
    rw [sz] at run adjust
    exact Grow.table_rule h plan refused run adjust before (close_plan h same)
  | success funded steps len vals capacity step after charge once =>
    obtain ⟨intact,adjust,published⟩ := f.success h step after
    have run := whole.follow (exit.normal intact)
    have eq (items) : Grow.completedEvents inner items =
        Grow.completedEvents (Method.padded m 2) items := by
      simp only [Grow.completedEvents,sz,Method.padded,Object.holes_size]
    rw [eq] at run
    exact Grow.normal_rule h plan funded steps len vals capacity run adjust published (close_plan h charge)
  | rolled funded lt values steps stop step old charge once dead =>
    obtain ⟨intact,adjust,before⟩ := f.rollback h step old
    have run := whole.follow (exit.unwind intact)
    have eq (items) : Grow.events inner items = Grow.events (Method.padded m 2) items := by
      simp only [Grow.events,sz,Method.padded,Object.holes_size]
    unfold tempSite at dead
    rw [sz] at run adjust dead
    rw [eq] at run once
    exact Grow.failure_rule h plan funded lt values steps stop run adjust before (close_plan h charge)
      once (fun j hit => close_preserves (dead j hit))


open Push in
theorem push (link : Header.Linked library p) : Push.Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b src k vs live valid legal guarded argOK ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (m:=m) (s:=s) (q:=q) (b:=b) live valid) ?_
  rintro ⟨h,plan⟩
  unfold Push.post
  split
  · exact available link h plan legal argOK hd ordinary safe (by omega) (by assumption)
  rename_i full
  split
  · exact excessive link h plan (Append.read_source h argOK).1 hd ordinary safe (by omega) (by assumption)
  have le : q.size < limit := by have := h.layout.legal.limit; have := h.layout.legal.space; omega
  let target := (localSite m s src).liveInt (next q)
  have f : Wrapper.Frame m (table m s src (next q)) := frame (b := target) h
  have view := Push.view (x:=src) (b:=target) h
  have borrow := (Append.read_source h argOK).1
  obtain ⟨_,root,_⟩ := (borrow.transport (fun _ _ => f.prior _) f.runtime).root
  have look : (table m s src (next q)).lookup "d26" = .ok (.loc src.loc) := rfl
  obtain ⟨lo,hi⟩ := grow_bounds le
  have enough : q.size < next q := lo
  refine inWrapper (i := Source.info "118:5" .void) (rest := tail k)
    (a := Source.addr "118:5" ty (Source.self "118:5")) (x := Source.readVar "118:19" "d27")
    (y := Source.addr "118:25" trackedTy (Source.pushArg "118:26")) link h plan legal guarded argOK
    (by omega) hi (by change q.size+1 ≤ _; exact lo) room f
    (prepare link h borrow hd ordinary (by omega) full le)
    (Object.addressOf (view.self _) view.vector.layout.direct.address)
    (Automatic.Site.readInt (s := localSite m s src) nonzero (h.body (arg := arg src)).runtime)
    (Object.addressOf (Eval.var look) root.address)
    (fun u v => ordinary u v) (fun j => safe j) cleanup

open Reserve in
theorem reserve (link : Header.Linked library p) : Reserve.Spec p concrete concretePlan := by
  intro γ m s q b n k vs live valid legal guarded _ ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (m := m) (s := s) (q := q) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  unfold Reserve.post
  split
  · exact excessive link false h plan (by omega) hd ordinary safe (by omega)
  split
  · rename_i small grow
    have cap := value (id := "d28") (n := n) (p := p) h "123:32"
    have bound := h.layout.legal.space
    refine inWrapper (i := Source.info "123:18" .void) (rest := tail reserveName k)
      (a := Source.addr "123:18" ty (Source.self "123:18")) (x := Source.readVar "123:32" "d28")
      (y := Source.null "123:35" ptrTy) link h plan legal guarded trivial (by omega) (by omega)
      (by change q.size + 0 ≤ _; omega) room (frame (id := "d28") (n := n) h)
      (prepare link h (by omega) grow hd ordinary (by omega)) (receiver h (by decide) _) ?_
      (Eval.cast Eval.lit (by decide) rfl) (fun u v => ordinary u v) (fun j => safe j) cleanup
    simpa only [Int.toNat_of_nonneg (show 0 ≤ n by omega)] using cap
  · exact short link false h plan (by omega) hd ordinary (by omega)


theorem destructor (link : Header.Linked library p) : Destructor p concrete concretePlan := by
  intro γ m s q b k vs live valid legal room
  refine Rule.inspect (usingPlan.read (s := s) (q := q) (m := m) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  obtain ⟨out,_,_,step,exact,charged,cut⟩ := retire (k := k) (vs := vs) link h plan legal room
  refine (cut γ).rule (post := destroyed concretePlan γ m s q b) ?_
  intro _
  unfold destroyed
  rw [show concretePlan.own = budget from rfl]
  iintro B
  iframe
  ipureintro
  exact ⟨rfl,rfl,s.entries_once h.layout.legal.separate,step,exact,charged.layout⟩

theorem install (link : Header.Linked library p) : Caller.Spec p views :=
  ⟨locals link,counters p,sharing,fun h hit => Layout.bound h (.inl (.inr hit)),
   constructor link,observers link,noGrowth link,push link,reserve link,
   Relocate.implementation link,destructor link,planDestructor p⟩

#print axioms install
end GrowthReplay
