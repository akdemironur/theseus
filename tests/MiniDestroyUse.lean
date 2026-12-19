import Theseus.Library.Mini.DestroyAPI

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

-- Observe complete release of the vector, each dynamic allocation and
-- finally the shared plan, at a live state before the caller continues.
example {v : Mini.View} {pv : PlanView} {p : Program} {s : Site}
    {q : Mini.State} {b : Budget} {k : Code} {vs : Stack} {w : Word}
    {Φ : Post} {R : Assertion} {m : Memory} {γ : GName}
    (vector : Destructor p v pv) (destroyPlan : PlanDestructor p pv)
    (live : v.live s q m) (plan : pv.live q.plan m) (legal : b.Legal)
    (room : m.blocks.size + 2*q.size + 2 ≤ 2^31)
    (next : ∀ out, Reclaim m out (2*q.size+2) (q.touches s) (q.touches s) →
      (s.entry :: releases q.items).Nodup →
      heap γ out ∗ R ⊢ wp p (.live k vs out) (w ++ (s.entry :: releases q.items)) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (.destroy dtorName (.loc s.loc) :: .destroy "" (.loc q.plan.loc) :: k) vs m)
        w Φ := by
  apply vector.use live plan legal room
  intro mid valid first _ once
  apply destroyPlan.use valid
  intro out last _
  have cleanup := last.mono (V := q.touches s) (F := q.plan.owns)
    (fun _ h => .inr h) (fun _ h => h)
  exact next out (first.trans cleanup) once

-- A live prefix can never justify omitting its final destructor.
example {xs : List Item} {x : Item} :
    releases (xs ++ [x]) ≠ releases xs := by
  intro same
  rw [releases_push] at same
  have bad := congrArg List.length same
  simp at bad
