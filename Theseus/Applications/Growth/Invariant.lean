import Theseus.Applications.Growth.Source
import Theseus.Library.Mini.GrowAPI
import Theseus.Library.Mini.CopyCredits
import Theseus.Library.Mini.AppendRules
import Theseus.Logic.JoinedCall
import Theseus.Framework.Progress

/-! Retain the application-specific prefix invariant and arithmetic composition laws.
The cursor and temporary names now come from the selected declarations. -/
namespace Theseus.Applications.Rebuild.Scan
open Library Library.Mini Mini.Grow
open Logic Logic.Indexed Mini.Copy

def index (i : Nat) : Block := { Method.param .int (.num i) with localDecl := some Syntax.idx.1.id }

def writes (t : Site) (u : Mini.State) (j r : Nat) := u.touches t r ∨ j = r

structure Frame (m : Memory) (s : Site) (q : Mini.State) (t : Site) (u : Mini.State) (j : Nat) (b : Budget) :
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
  lookup : m.lookup Syntax.tmp.1.id = .ok (.loc t.loc)
  cursor : m.lookup Syntax.idx.1.id = .ok (.loc ⟨j,0⟩)
  slot : Slot m ⟨j,0⟩ (index u.size) 0 .int .live (.num u.size)
  outside : ¬q.touches s j ∧ ¬u.touches t j
  receiver : ∃ a : Nat, m.lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧ ¬q.touches s a ∧
    ¬writes t u j a ∧ m.blocks[a]? = some (some (Method.self cls s.loc))

abbrev test := loopTest Syntax.condition Syntax.body .skip
abbrev again := Instr.again Syntax.condition Syntax.body .skip

/-- The first `n` copies completed and the corresponding new objects
are still owned. A failed attempt adds only holes before the exception. -/
structure Progress (m out : Memory) (s : Site) (q : Mini.State) (t : Site) (u v : Mini.State)
    (j : Nat) (c : Budget) (n d : Nat) : Prop where
  effect : Added m out (7*n+d) (writes t u j) (inside v.items)
  start : v.items.take u.size = u.items
  size : v.size = u.size + n
  table : v.table = u.table
  cap : v.cap = u.cap
  fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r
  frame : Frame out s q t v j c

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

theorem Frame.context (f : Frame m s q t u j b) : Context m s q := by
  obtain ⟨a,look,nz,free,_,live⟩ := f.receiver
  exact ⟨a,look,nz,free,live⟩

variable {m mid out : Memory} {s t : Site} {q u v w : Mini.State} {n j d : Nat} {b c : Budget}

theorem paid_snoc (h : Passed b n c) (a : c.allocations ≠ 0) (x : c.copies ≠ 0) :
    Passed b (n+1) (Append.nextBudget c) := by
  induction h with
  | nil => exact .step a x (.nil _)
  | step ha hx _ ih => exact .step ha hx (ih a x)

theorem Frame.original_free (f : Frame m s q t u j b) {r} (own : q.owns s r) :
    ¬ writes t u j r := by
  rintro ((temp|plan)|rfl)
  · exact f.apart _ own temp
  · rw [f.shared] at plan
    exact f.original.layout.external _ own plan
  · exact f.outside.1 (.inl own)

theorem Frame.advance (f : Frame m s q t u j b)
    (eff : Added m out (7*n+d) (writes t u j) (inside v.items))
    (start : v.items.take u.size = u.items)
    (size : v.size = u.size + n) (table : v.table = u.table) (cap : v.cap = u.cap)
    (fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r)
    (tmp : Ready out t v) (plan : PlanAt out q.plan c) (legal : c.Legal)
    (shared : v.plan = q.plan) (bound : v.size ≤ q.size)
    (values : v.contents = q.contents.take v.size)
    (slot : Slot out ⟨j,0⟩ (index v.size) 0 .int .live (.num v.size)) :
    Progress m out s q t u v j c n d := by
  have old (r) (lt : r < m.blocks.size) (hit : v.owns t r) : u.owns t r := by
    rcases hit with site|⟨pos,eq⟩|item
    · exact .inl site
    · exact .inr (.inl ⟨cap ▸ pos,table ▸ eq⟩)
    · exact .inr (.inr ((fresh r item).resolve_right (Nat.not_le_of_gt lt)))
  have original := f.original.replan plan.layout (fun _ own lt => eff.same _ lt (f.original_free own))
  have names (id) : out.lookup id = m.lookup id := by simp only [Memory.lookup,eff.scopes]
  have free (r) (lt : r < m.blocks.size) (outside : ¬u.touches t r) : ¬v.touches t r := by
    rintro (hit|hit)
    · exact outside (.inl (old r lt hit))
    · rw [shared,← f.shared] at hit
      exact outside (.inr hit)
  refine ⟨eff,start,size,table,cap,fresh,original,tmp,plan,legal,shared,cap.symm ▸ f.space,
    bound,values,fun r own hit => f.apart r own (old r (f.original.present (.inl own)) hit),
    (names _).trans f.lookup,(names _).trans f.cursor,slot,⟨f.outside.1,?_⟩,?_⟩
  · exact free _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose f.outside.2
  obtain ⟨a,look,nz,no,stay,atSelf⟩ := f.receiver
  have lt := (Array.getElem?_eq_some_iff.mp atSelf).choose
  refine ⟨a,(names _).trans look,nz,no,?_,(eff.same _ lt stay).trans atSelf⟩
  rintro (hit|eq)
  · exact free _ lt (fun old => stay (.inl old)) hit
  · exact stay (.inr eq)

theorem Frame.initial (f : Frame m s q t u j b) : Progress m m s q t u u j b 0 0 :=
  ⟨Added.changes (Changes.refl _ _),List.take_length, rfl,rfl,rfl,fun _ hit => .inl hit,f⟩

theorem Progress.prepend (f : Frame m s q t u j b) (a : Progress m mid s q t u v j c 1 0)
    {final : Budget} (z : Progress mid out s q t v w j final n d) :
    Progress m out s q t u w j final (n+1) d := by
  have sz := a.effect.size
  have before (r) (lt : r < m.blocks.size) (hit : writes t v j r) : writes t u j r := by
    rcases hit with ((site|⟨pos,eq⟩|item)|plan)|eq
    · exact .inl (.inl (.inl site))
    · exact .inl (.inl (.inr (.inl ⟨a.cap ▸ pos,a.table ▸ eq⟩)))
    · exact .inl (.inl (.inr (.inr ((a.fresh r item).resolve_right (Nat.not_le_of_gt lt)))))
    · rw [a.frame.shared,← f.shared] at plan
      exact .inl (.inr plan)
    · exact .inr eq
  have grows (r) (hit : inside v.items r) : inside w.items r := by
    obtain ⟨x,mem,own⟩ := hit
    rw [← z.start] at mem
    exact ⟨x,List.mem_of_mem_take mem,own⟩
  refine ⟨?_,?_,by rw [z.size,a.size];omega,z.table.trans a.table,z.cap.trans a.cap,?_,z.frame⟩
  · rw [show 7*(n+1)+d = (7*1+0)+(7*n+d) by omega]
    exact a.effect.trans z.effect before grows (fun _ hit => hit)
  · have le : u.size ≤ v.size := by rw [a.size];omega
    rw [← a.start,← z.start,List.take_take,Nat.min_eq_left le]
  · intro r hit
    rcases z.fresh r hit with prior|new
    · exact a.fresh _ prior
    · exact .inr (by omega)

end Theseus.Applications.Rebuild.Scan
