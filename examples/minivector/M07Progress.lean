import M06Append

namespace Theseus.Library.Mini

/-- The roots of successful copies, indexed from the store before the
first append. The failed constructor never extends this prefix. -/
def Located (base : Nat) (u : State) :=
  ∀ i x, u.Borrow i x → x.root = base + 7*i + 2

theorem Located.push {base : Nat} {u : State} {m : Memory} {x : Item}
    (old : Located base u) (size : m.blocks.size = base + 7*u.size) :
    Located base (u.push (Append.nextItem m x)) := by
  intro i y hit
  by_cases lt : i < u.size
  · exact old i y (hit.kept lt)
  have hi := hit.within
  rw [State.push_size] at hi
  have eq : i = u.size := by omega
  subst i
  unfold State.Borrow State.push State.size at hit
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hit
  have same : Append.nextItem m x = y := Option.some.inj hit
  rw [← same,Append.nextItem,size]

end Theseus.Library.Mini

/-! A prefix copy has two live vectors sharing one plan. Its footprint
and the accounting for a failed attempt depend on the names bound by
the caller, independently of the guard, update or exception handler. -/
namespace Theseus.Library.Mini.Prefix
open Logic Logic.Indexed Copy

structure Names where
  tmp : String
  cursor : String

def index (cursor : String) (i : Nat) : Block := { Method.param .int (.num i) with localDecl := some cursor }

def writes (t : Site) (u : State) (j r : Nat) := u.touches t r ∨ j = r

structure Frame (ids : Names) (m : Memory) (s : Site) (q : State) (t : Site) (u : State) (j : Nat) (b : Budget) :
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
  lookup : m.lookup ids.tmp = .ok (.loc t.loc)
  cursor : m.lookup ids.cursor = .ok (.loc ⟨j,0⟩)
  slot : Slot m ⟨j,0⟩ (index ids.cursor u.size) 0 .int .live (.num u.size)
  outside : ¬q.touches s j ∧ ¬u.touches t j
  receiver : ∃ a : Nat, m.lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧ ¬q.touches s a ∧
    ¬writes t u j a ∧ m.blocks[a]? = some (some (Method.self cls s.loc))

/-- The first `n` copies completed and the corresponding new objects
are still owned. A failed attempt adds only holes before the exception. -/
structure Progress (ids : Names) (m out : Memory) (s : Site) (q : State) (t : Site) (u v : State)
    (j : Nat) (c : Budget) (n d : Nat) : Prop where
  effect : Added m out (7*n+d) (writes t u j) (inside v.items)
  start : v.items.take u.size = u.items
  size : v.size = u.size + n
  table : v.table = u.table
  cap : v.cap = u.cap
  fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r
  located : ∀ base, m.blocks.size = base + 7*u.size → Located base u → Located base v
  frame : Frame ids out s q t v j c

variable {ids : Names} {m : Memory} {s t : Site} {q u : State} {j : Nat} {b : Budget}

theorem Frame.context (f : Frame ids m s q t u j b) : Context m s q := by
  obtain ⟨a,look,nz,free,_,live⟩ := f.receiver
  exact ⟨a,look,nz,free,live⟩

variable {m mid out : Memory} {s t : Site} {q u v w : State} {n j d : Nat} {b c : Budget}

theorem Frame.original_free (f : Frame ids m s q t u j b) {r} (own : q.owns s r) :
    ¬ writes t u j r := by
  rintro ((temp|plan)|rfl)
  · exact f.apart _ own temp
  · rw [f.shared] at plan
    exact f.original.layout.external _ own plan
  · exact f.outside.1 (.inl own)

theorem Frame.advance (f : Frame ids m s q t u j b)
    (eff : Added m out (7*n+d) (writes t u j) (inside v.items))
    (start : v.items.take u.size = u.items)
    (size : v.size = u.size + n) (table : v.table = u.table) (cap : v.cap = u.cap)
    (fresh : ∀ r, inside v.items r → inside u.items r ∨ m.blocks.size ≤ r)
    (located : ∀ base, m.blocks.size = base + 7*u.size → Located base u → Located base v)
    (tmp : Ready out t v) (plan : PlanAt out q.plan c) (legal : c.Legal)
    (shared : v.plan = q.plan) (bound : v.size ≤ q.size)
    (values : v.contents = q.contents.take v.size)
    (slot : Slot out ⟨j,0⟩ (index ids.cursor v.size) 0 .int .live (.num v.size)) :
    Progress ids m out s q t u v j c n d := by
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
  refine ⟨eff,start,size,table,cap,fresh,located,original,tmp,plan,legal,shared,cap.symm ▸ f.space,
    bound,values,fun r own hit => f.apart r own (old r (f.original.present (.inl own)) hit),
    (names _).trans f.lookup,(names _).trans f.cursor,slot,⟨f.outside.1,?_⟩,?_⟩
  · exact free _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose f.outside.2
  obtain ⟨a,look,nz,no,stay,atSelf⟩ := f.receiver
  have lt := (Array.getElem?_eq_some_iff.mp atSelf).choose
  refine ⟨a,(names _).trans look,nz,no,?_,(eff.same _ lt stay).trans atSelf⟩
  rintro (hit|eq)
  · exact free _ lt (fun old => stay (.inl old)) hit
  · exact stay (.inr eq)

theorem Frame.initial (f : Frame ids m s q t u j b) : Progress ids m m s q t u u j b 0 0 :=
  ⟨Added.changes (Changes.refl _ _),List.take_length, rfl,rfl,rfl,fun _ hit => .inl hit,fun _ _ h => h,f⟩

theorem Progress.prepend (f : Frame ids m s q t u j b) (a : Progress ids m mid s q t u v j c 1 0)
    {final : Budget} (z : Progress ids mid out s q t v w j final n d) :
    Progress ids m out s q t u w j final (n+1) d := by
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
  refine ⟨?_,?_,by rw [z.size,a.size];omega,z.table.trans a.table,z.cap.trans a.cap,?_,?_,z.frame⟩
  · rw [show 7*(n+1)+d = (7*1+0)+(7*n+d) by omega]
    exact a.effect.trans z.effect before grows (fun _ hit => hit)
  · have le : u.size ≤ v.size := by rw [a.size];omega
    rw [← a.start,← z.start,List.take_take,Nat.min_eq_left le]
  · intro r hit
    rcases z.fresh r hit with prior|new
    · exact a.fresh _ prior
    · exact .inr (by omega)
  · intro base offset old
    exact z.located base (by rw [sz,a.size]; omega) (a.located base offset old)

end Theseus.Library.Mini.Prefix
