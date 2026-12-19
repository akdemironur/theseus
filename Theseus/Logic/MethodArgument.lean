import Theseus.Logic.Segment

namespace Theseus.Logic.Arguments

variable {p : Program} {m : Memory} {i : Info} {k : Code} {vs : Stack}

/-- A direct member receiver stays first. A single explicit argument
therefore has a unique position even when evaluation changes the store. -/
theorem member {fn : String} {self arg : Expr} (method : isMethod p fn = true) :
    To p (.live (.eval (.call i fn [self,arg]) :: k) vs m)
      (.live (.eval self :: .eval arg :: .invoke i fn [0,1] :: k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | call => exact .refl
  | callOrder _ order =>
    have mem := (mem_orders_iff (pin := isMethod p fn)).mpr order
    rw [method] at mem
    change _ ∈ [[(self,0),(arg,1)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .refl

end Theseus.Logic.Arguments
