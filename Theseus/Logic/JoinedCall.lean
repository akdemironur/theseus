import Theseus.Logic.Arguments

/-! A call with two stable operands may evaluate them in either order.
After gathering them the invocation is identical. A nonempty proof of
one such invocation can therefore justify both branches, even when the
body allocates and the final store is existentially quantified. -/
namespace Theseus.Logic
open CoreLife (outgoing mem_outgoing)

variable {p : Program} {i : Info} {fn : String} {order order' : List Nat} {k : Code}
  {vs stack stack' : Stack} {m : Memory} {stop : State} {word : List RollbackTrace.Event}

theorem Segment.reorder
    (run : Segment p (.live (.invoke i fn order :: k) stack m) stop word)
    (step : .live (.invoke i fn order :: k) stack m ≠ stop)
    (same : gather order' stack' = gather order stack) :
    Segment p (.live (.invoke i fn order' :: k) stack' m) stop word := by
  have eq : outgoing p (.live (.invoke i fn order' :: k) stack' m) =
      outgoing p (.live (.invoke i fn order :: k) stack m) := by
    change [(dispatch p (.invoke i fn order') k stack' m).2] =
      [(dispatch p (.invoke i fn order) k stack m).2]
    simp only [dispatch,invokeVirtual,invoke,same]
  have transport (u) (h : Step p .all (.live (.invoke i fn order' :: k) stack' m) u) :
      Step p .all (.live (.invoke i fn order :: k) stack m) u :=
    mem_outgoing.mp (eq ▸ mem_outgoing.mpr h)
  cases run with
  | refl => exact (step rfl).elim
  | next obs rest =>
    exact Segment.next (fun u h => obs u (transport u h)) (fun u h => rest u (transport u h))

theorem Segment.call2 {a b : Expr} {x y : Value}
    (run : Segment p (.live (.invoke i fn [0,1] :: k) (y :: x :: vs) m) stop word)
    (step : .live (.invoke i fn [0,1] :: k) (y :: x :: vs) m ≠ stop)
    (left : Eval p a m x m) (right : Eval p b m y m) :
    Segment p (.live (.eval (.call i fn [a,b]) :: k) vs m) stop word :=
  Arguments.call2 (C := fun s => Segment p s stop word)
    (fun _ _ first rest => first.trans rest)
    (Segment.next (w := []) (v := word) (fun _ _ => rfl)) left right
    (fun _ _ hd => run.reorder step hd)

end Theseus.Logic
