import Theseus.Library.Mini.AppendAbort

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

def make (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) : Tracked.Build :=
  ⟨charged m s q src b,q.plan,src.value⟩

def rest (k : Code) : Code := .drop :: .exec Source.appendInc :: exit k
def assign (k : Code) : Code :=
  .eval Source.appendLeft :: .binary (Source.info "59:5" ptrTy .lvalue) "=" true ::
    .leave :: rest k

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem start :
    To p (.live (writes k) vs m) (.live (.eval Source.appendRight :: assign k) vs m.enter) := by
  let i := Source.info "59:5" ptrTy .lvalue
  let e := Expr.binary i "=" Source.appendLeft Source.appendRight
  refine To.step (u := .live (.eval (.cleanup i e) :: rest k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval e :: .leave :: rest k) vs m.enter) rfl rfl ?_
  exact Segment.one rfl rfl

theorem failed (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (zero : b.copies = 0)
    (room : m.blocks.size + 8 ≤ 2^31) (safe : escapesCleanup (Catch.object (m.blocks.size+7)) k = false) :
    unwind p (.live (.invoke i appendName order :: k) stack m) m s q (b.spend .allocation) 7 72 k vs := by
  let f := make m s q src b
  obtain ⟨paid,change⟩ := paid (src := src) (s := s) plan
  have sz : f.m.blocks.size = m.blocks.size+2 := by
    change (charged m s q src b).blocks.size = _
    rw [change.size,size]
  have ex : f.ex = Catch.object (m.blocks.size+7) := by rw [Tracked.Build.ex,sz]
  refine abort (out := Method.padded f.m 5) (rest := rest k) (d := 6) h paid.padded
    (change.trans (Changes.holes _ 5 _)) rfl ?_
  refine (charge link h plan borrow hd ordinary legal ok (by omega)).trans (start.trans ?_)
  have throw := Tracked.Build.failed_scope (f := f) (src := src) (k := assign k) (rest := rest k)
    (s := (Source.info "59:15").atLoc) (t := (Source.info "59:19").atLoc) (vs := vs)
    link paid (retained plan borrow apart) rfl ((Budget.untouched (c := .allocation) b).1.trans zero)
    (by rw [sz];exact room) (read plan) (fun a v => ordinary a v)
    (by rw [ex]; exact safe) rfl
  rw [show (Method.padded f.m 5).blocks.size = f.m.blocks.size+5 from Object.holes_size _ _]
  exact throw

def result (m : Memory) (s : Site) (q : State) (src : Item) (b : Budget) :=
  ((make m s q src b).adjusted (b.spend .allocation)).allocated

theorem copied (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (room : m.blocks.size + 7 ≤ 2^31) :
    To p (.live (.invoke i appendName order :: k) stack m)
      (.live (assign k) (.ptr (make m s q src b).x.loc :: vs) (result m s q src b).enter) := by
  let f := make m s q src b
  obtain ⟨paid,change⟩ := paid (src := src) (s := s) plan
  refine (charge link h plan borrow hd ordinary legal ok (by omega)).trans (start.trans ?_)
  refine Tracked.Build.new_copy (f := f) (s := (Source.info "59:15").atLoc)
    (t := (Source.info "59:19").atLoc) link paid (retained plan borrow apart) rfl
    (legal.spend _) (by rw [(Budget.untouched (c := .allocation) b).1]; exact available) ?_ (read plan) (fun a v => ordinary a v)
  change (charged m s q src b).blocks.size + 5 ≤ _
  rw [change.size,size]
  exact room

end Theseus.Library.Mini.Append
