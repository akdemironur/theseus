import Theseus.Library.Mini.Prefix
import Theseus.Applications.Growth.Source
import Theseus.Library.Mini.GrowAPI
import Theseus.Library.Mini.CopyCredits
import Theseus.Logic.JoinedCall
import Theseus.Framework.Progress

/-! Retain the application-specific prefix invariant and arithmetic composition laws.
The cursor and temporary names now come from the selected declarations. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Mini.Copy

def names : Prefix.Names := ⟨Syntax.tmp.1.id,Syntax.idx.1.id⟩
abbrev index := Prefix.index names.cursor
abbrev writes := Prefix.writes
abbrev Frame := Prefix.Frame names
abbrev Progress := Prefix.Progress names

abbrev test := loopTest Syntax.condition Syntax.body .skip
abbrev again := Instr.again Syntax.condition Syntax.body .skip

def Run (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : Mini.State) (t : Site)
    (u : Mini.State) (j : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out v n c, Passed b n c ∧
    ((v.size = q.size ∧ Progress m out s q t u v j c n 0 ∧
        To p start (.live k vs out)) ∨
     (v.size < q.size ∧ ∃ d code final, Refused c d code final ∧
        Progress m out s q t u v j final n d ∧
        To p start (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock code)))))

variable {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}

theorem Frame.context (f : Frame m s q t u j b) : Context m s q :=
  Prefix.Frame.context f

variable {m mid out : Memory} {s t : Site} {q u v w : Mini.State} {n j d : Nat} {b c : Budget}

alias paid_snoc := Copy.Passed.snoc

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

end Theseus.Applications.Rebuild.Scan
