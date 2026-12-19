import Theseus.Library.Mini.CopyProgress

namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}
  {x : Item} {k : Code} {vs : Stack}

def tail (k : Code) : Code := .drop :: .exec Source.copyInc :: .leave :: again :: k

def invoke (m : Memory) (t : Site) (x : Item) (k : Code) (vs : Stack) : Theseus.State :=
  .live (.invoke (Source.info "69:7" .void) appendName [0,1] :: tail k)
    (.loc x.loc :: .ptr t.loc :: vs) m.enter

theorem Frame.indexAt (f : Frame m s q t u j b) (pos : String) :
    Eval p (Source.readVar pos "d20") m (.num u.size) m :=
  eval_read (Eval.var f.cursor) f.slot (by intro h; cases h)

theorem Frame.guard (f : Frame m s q t u j b) :
    Eval p Source.copyGuard m (boolean (u.size < q.size)) m := by
  have eq : decide ((u.size : Int) < (q.size : Int)) = decide (u.size < q.size) := by simp
  rw [← eq]
  exact Eval.binary (f.indexAt _) ((f.context.inside f.original.vector).loadCount _) rfl rfl rfl rfl

theorem Frame.entry (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) :
    Tracked.Members m.enter u.plan x ∧ Fits x.value ∧ ∀ r, x.owns r → ¬u.plan.owns r := by
  rw [f.shared]
  exact ⟨Tracked.Members.dynamic (f.original.enter.items _ borrow.mem),
    f.original.layout.legal.representable _ borrow.mem,
    fun _ own => f.original.layout.external _ (.inr (.inr ⟨x,borrow.mem,own⟩))⟩

theorem Frame.entered (f : Frame m s q t u j b) : PlanAt m.enter u.plan b := by
  rw [f.shared]
  exact f.plan.enter

theorem call {stop : Theseus.State} (f : Frame m s q t u j b) (borrow : q.Borrow u.size x)
    (ne : invoke m t x k vs ≠ stop) (run : To p (invoke m t x k vs) stop) :
    To p (.live (.exec Source.copyStep :: again :: k) vs m) stop := by
  have left : Eval p (Source.tempAddress "69:7") m.enter (.ptr t.loc) m.enter :=
    Object.addressOf (Eval.var (by exact f.lookup)) f.tmp.enter.layout.vector.direct.address
  have idx : Eval p (Source.readVar "69:24" "d20") m.enter (.num u.size) m.enter :=
    eval_read (Eval.var (by exact f.cursor))
      (f.slot.transport (out := m.enter) rfl f.original.runtime) (by intro h; cases h)
  have right : Eval p Source.copyArg m.enter (.loc x.loc) m.enter :=
    Eval.cast ((f.context.enter.inside f.original.enter.vector).element
      f.original.enter borrow _ _ idx) (by decide) rfl
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval Source.copyOne :: tail k) vs m.enter) rfl rfl ?_
  exact Segment.call2 run ne left right

theorem Frame.disjoint (f : Frame m s q t u j b) : ¬u.touches t j := f.outside.2

theorem Frame.more (f : Frame m s q t u j b) (borrow : q.Borrow u.size x) : u.size < u.cap :=
  Nat.lt_of_lt_of_le borrow.within f.space

end Theseus.Library.Mini.Copy
