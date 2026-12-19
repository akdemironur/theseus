import Theseus.Library.Mini.GrowSyntax
import Theseus.Library.Mini.AppendRules
import Theseus.Logic.JoinedCall
import Theseus.Logic.ManyRules

/-! Loop invariant for copying a prefix. The temporary and original
share exactly one budget, with disjoint tables and objects. They can
both be read at the loop boundary and immediately before unwinding. -/
namespace Theseus.Library.Mini.Copy
open Logic Logic.Indexed

def index (i : Nat) : Block := { Method.param .int (.num i) with localDecl := some "d20" }

def writes (t : Site) (u : State) (j r : Nat) := u.touches t r ∨ j = r

structure Frame (m : Memory) (s : Site) (q : State) (t : Site) (u : State) (j : Nat) (b : Budget) :
    Prop where
  original : Ready m s q
  tmp : Ready m t u
  plan : PlanAt m q.plan b
  legal : b.Legal
  shared : u.plan = q.plan
  space : q.size ≤ u.cap
  bound : u.size ≤ q.size
  values : u.contents = q.contents.take u.size
  apart : ∀ r, q.owns s r → ¬u.owns t r
  lookup : m.lookup "d19" = .ok (.loc t.loc)
  cursor : m.lookup "d20" = .ok (.loc ⟨j,0⟩)
  slot : Slot m ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size)
  outside : ¬q.touches s j ∧ ¬u.touches t j
  receiver : ∃ a : Nat, m.lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧ ¬q.touches s a ∧
    ¬writes t u j a ∧ m.blocks[a]? = some (some (Method.self cls s.loc))

inductive Passed : Budget → Nat → Budget → Prop
  | nil (b : Budget) : Passed b 0 b
  | step {b c : Budget} {n : Nat} : b.allocations ≠ 0 → b.copies ≠ 0 →
      Passed (Append.nextBudget b) n c → Passed b (n+1) c

inductive Refused (b : Budget) : Nat → Int → Budget → Prop
  | allocation : b.allocations = 0 → Refused b 2 71 b
  | copy : b.allocations ≠ 0 → b.copies = 0 → Refused b 7 72 (b.spend .allocation)

abbrev test := loopTest Source.copyGuard Source.copyStep .skip
abbrev again := Instr.again Source.copyGuard Source.copyStep .skip

/-- The first `n` copies completed and the corresponding new objects
are still owned. A failed attempt adds only holes before the exception. -/
structure Progress (m out : Memory) (s : Site) (q : State) (t : Site) (u v : State)
    (j : Nat) (c : Budget) (n d : Nat) : Prop where
  effect : Added m out (7*n+d) (writes t u j) (inside v.items)
  start : v.items.take u.size = u.items
  size : v.size = u.size + n
  table : v.table = u.table
  cap : v.cap = u.cap
  fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r
  frame : Frame out s q t v j c

def Run (p : Program) (start : Theseus.State) (m : Memory) (s : Site) (q : State) (t : Site)
    (u : State) (j : Nat) (b : Budget) (k : Code) (vs : Stack) :=
  ∃ out v n c, Passed b n c ∧
    ((v.size = q.size ∧ Progress m out s q t u v j c n 0 ∧
        To p start (.live k vs out)) ∨
     (v.size < q.size ∧ ∃ d code final, Refused c d code final ∧
        Progress m out s q t u v j final n d ∧
        To p start (.live (.propagate (Catch.object out.blocks.size) :: again :: k) vs
          (Dynamic.install out (Dynamic.Rollback.errorBlock code)))))

variable {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}

theorem Frame.context (f : Frame m s q t u j b) : Context m s q := by
  obtain ⟨a,look,nz,free,_,live⟩ := f.receiver
  exact ⟨a,look,nz,free,live⟩

end Theseus.Library.Mini.Copy
