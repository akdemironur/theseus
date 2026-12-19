import Theseus.Library.Mini.AssignExact

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini

variable {p : Program} {m : Memory} {s t : Site} {q r : Mini.State} {b : Budget}
  {k : Code} {vs : Stack} {i : Info} (link : Header.Linked library p)
  (ordinary : Object.Ordinary k) (target : Ready m s q)

include link ordinary target

example (donor : Ready m t r) (plan : PlanAt m q.plan b) (legal : b.Legal)
    (shared : r.plan = q.plan) (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (space : m.blocks.size + 2*q.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.invoke i assignName [0,1] :: k) (.loc t.loc :: .ptr s.loc :: vs) m)
        (.live k (.loc s.loc :: vs) out) (releases q.items) ∧
      Expired m out q.dynamic ∧ (∀ j, r.dynamic j → out.blocks[j]? = m.blocks[j]?) ∧
      Ready out s r ∧ Ready out t (Mini.State.empty r.plan) := by
  obtain ⟨out,path,step,left,right,_⟩ := Transfer.assign (i := i) (order := [0,1])
    (stack := .loc t.loc :: .ptr s.loc :: vs) (vs := vs)
    link target donor plan legal shared apart rfl ordinary space
  exact ⟨out,path,Transfer.expired target left right shared step,
    fun _ => Transfer.kept donor shared apart step,left,right⟩

example (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i assignName [0,1] :: k) (.loc s.loc :: .ptr s.loc :: vs) m)
      (.live k (.loc s.loc :: vs) (Method.padded m 1)) :=
  Transfer.self link target rfl ordinary space

-- Self assignment cannot satisfy the disjoint transfer premise.
omit link ordinary target in
example : ¬(∀ j, q.owns s j → ¬r.owns s j) :=
  fun apart => Transfer.distinct apart rfl
