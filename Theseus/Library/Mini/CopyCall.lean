import Theseus.Library.Mini.Prefix
import Theseus.Library.Mini.GrowSyntax

/-! Loop invariant for copying a prefix. The temporary and original
share exactly one budget, with disjoint tables and objects. They can
both be read at the loop boundary and immediately before unwinding. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

def names : Prefix.Names := ⟨"d19","d20"⟩
abbrev index := Prefix.index names.cursor
abbrev writes := Prefix.writes
abbrev Frame := Prefix.Frame names
abbrev Progress := Prefix.Progress names

abbrev test := loopTest Source.copyGuard Source.copyStep .skip
abbrev again := Instr.again Source.copyGuard Source.copyStep .skip

def Run (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State) (t : Site)
    (u : State) (j : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out v n c, Passed b n c ∧
    ((v.size = q.size ∧ Progress m out s q t u v j c n 0 ∧
        To p start (.live k vs out)) ∨
     (v.size < q.size ∧ ∃ d code final, Refused c d code final ∧
        Progress m out s q t u v j final n d ∧
        To p start (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock code)))))

variable {p : Program} {m mid out : Memory} {s t : Site} {q u v w : State} {n j d : Nat}
  {b c : Budget} {x : Item} {k : Code} {vs : Stack}

theorem Frame.context (f : Frame m s q t u j b) : Context m s q :=
  Prefix.Frame.context f

/-! Compose any number of completed copies and at most one refused
attempt. Old table entries keep their identities. The effect of an
iteration on earlier slots stays inside the original footprint. -/
theorem Frame.original_free (f : Frame m s q t u j b) {r} (own : q.owns s r) :
    ¬ writes t u j r :=
  Prefix.Frame.original_free f own

theorem Frame.advance (f : Frame m s q t u j b)
    (eff : Added m out (7*n+d) (writes t u j) (inside v.items))
    (start : v.items.take u.size = u.items)
    (size : v.size = u.size + n) (table : v.table = u.table) (cap : v.cap = u.cap)
    (fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r)
    (tmp : Ready out t v) (plan : PlanAt out q.plan c) (legal : c.Legal)
    (shared : v.plan = q.plan) (bound : v.size ≤ q.size)
    (values : v.contents = q.contents.take v.size)
    (slot : Slot out ⟨j,0⟩ (index v.size) 0 .int .live (.num v.size)) :
    Progress m out s q t u v j c n d :=
  Prefix.Frame.advance f eff start size table cap fresh tmp plan legal shared bound values slot

theorem Frame.initial (f : Frame m s q t u j b) : Progress m m s q t u u j b 0 0 :=
  Prefix.Frame.initial f

theorem Progress.prepend (f : Frame m s q t u j b) (a : Progress m mid s q t u v j c 1 0)
    {final : Budget} (z : Progress mid out s q t v w j final n d) :
    Progress m out s q t u w j final (n+1) d :=
  Prefix.Progress.prepend f a z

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
