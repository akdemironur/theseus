import Theseus.Repair

namespace Theseus.CoreLife.Repair
open Ledger

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

private def sample (g : Nat) (ph : Phase) : State :=
  .live [] [] ⟨#[none,some (object g ph)],[owner]⟩

private theorem symbolic {s : State} {g : Nat} {ph : Phase}
    (view : valid (root g ph) s = valid (root g ph) (sample g ph)) :
    valid (root g ph) s = true := by
  rw [view]
  have check : checkRoot ⟨#[none,some (object g ph)],[owner]⟩ ⟨ticket g,ph,[]⟩ = true := by
    change (decide (Storage.auto = .auto ∧ ph = ph ∧ g = g ∧
      (some "x" : Option String) ≠ none ∧ "~X".isEmpty = false ∧ address.block ≠ 0) && true) = true
    simp [address]
    all_goals decide
  change (((true && (checkRoot _ _ && true)) && true) && true) = true
  rw [check]
  rfl

private theorem reserve (g : Nat) : replay (root g .ended) [.reserved address (g+1)] =
    some (root (g+1) .reserved) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

private theorem retire (g : Nat) : replay (root g .reserved) [.retired address g] =
    some (root g .ended) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

local macro "quiet" : tactic =>
  `(tactic| (refine Straight.silent ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · local_eq
             · local_eq
             · first | local_eq | (apply symbolic; local_eq)
             · local_eq
             · local_eq
             · local_eq))

/-- All remaining statements remain symbolic. A failed argument never starts the constructor. -/
theorem failure (xs : List Bool) (g : Nat) (form : Bool) (bs : List Bool) :
    Straight (program xs) (point g (form :: bs))
      [.reserved address (g+1),.retired address (g+1)] (point (g+1) bs) := by
  unfold point
  repeat quiet
  refine Straight.front (u := [.reserved address (g+1)]) (d := root (g+1) .reserved)
    (w := [.retired address (g+1)]) (by local_eq) (by local_eq)
    (symbolic (by local_eq)) (by local_eq) (by local_eq)
    (by local_eq) (reserve g) ?_
  cases form <;> (
    repeat quiet
    refine Straight.front (u := [.retired address (g+1)]) (d := root (g+1) .ended)
      (w := []) (by local_eq) (by local_eq)
      (symbolic (by local_eq)) (by local_eq) (by local_eq)
      (by local_eq) (retire _) ?_
    repeat first | (refine arrived ?_ ?_ <;> local_eq) | quiet)


def finalEvents (g : Nat) : List Event :=
  [.reserved address (g+1), .started address (g+1), .published address (g+1),
   .automatic (ticket (g+1)), .retired address (g+1)]

private theorem beginReplacement (g : Nat) :
    replay (root g .reserved) [.started address g] = some (root g .constructing) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

private theorem publication (g : Nat) :
    replay (root g .constructing) [.published address g] = some (root g .live) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

private theorem implicitEntry (g : Nat) :
    replay (root (g+1) .live) [.automatic (ticket (g+1))] = some (after (g+1)) := by
  simp [replay,root,after,ticket,post,advance,Event.entry]

def done (g : Nat) : Point := ⟨.final (.normal 0), after (g+1)⟩

theorem success (xs : List Bool) (g : Nat) :
    Straight (program xs) (point g []) (finalEvents g) (done g) := by
  unfold point
  repeat quiet
  refine Straight.front (u := [.reserved address (g+1)]) (d := root (g+1) .reserved)
    (w := [.started address (g+1), .published address (g+1),
      .automatic (ticket (g+1)), .retired address (g+1)])
    (by local_eq) (by local_eq) (symbolic (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (reserve g) ?_
  repeat quiet
  refine Straight.front (u := [.started address (g+1)]) (d := root (g+1) .constructing)
    (w := [.published address (g+1), .automatic (ticket (g+1)), .retired address (g+1)])
    (by local_eq) (by local_eq) (symbolic (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (beginReplacement _) ?_
  refine Straight.front (u := [.published address (g+1)]) (d := root (g+1) .live)
    (w := [.automatic (ticket (g+1)), .retired address (g+1)])
    (by local_eq) (by local_eq) (symbolic (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (publication _) ?_
  repeat quiet
  refine Straight.front (u := [.automatic (ticket (g+1))]) (d := after (g+1))
    (w := [.retired address (g+1)])
    (by local_eq) (by local_eq) (symbolic (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (implicitEntry g) ?_
  repeat quiet
  refine Straight.front (u := [.retired address (g+1)]) (d := after (g+1)) (w := [])
    (by local_eq) (by local_eq) (by local_eq)
    (by local_eq) (by local_eq) (by local_eq) (by local_eq) ?_
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | quiet

def failedEvents (g : Nat) : List Bool → List Event
  | [] => []
  | _ :: xs => .reserved address (g+1) :: .retired address (g+1) :: failedEvents (g+1) xs

theorem series (xs bs : List Bool) (g : Nat) :
    Straight (program xs) (point g bs) (failedEvents g bs) (point (g + bs.length) []) := by
  induction bs generalizing g with
  | nil => exact .refl
  | cons f bs ih =>
    rw [List.length_cons,show g + (bs.length + 1) = g+1 + bs.length by omega]
    exact (failure xs g f bs).trans (ih (g+1))

def word (xs : List Bool) := (initialEvents ++ failedEvents 0 xs) ++ finalEvents xs.length

theorem complete (xs : List Bool) :
    Straight (program xs) (start (program xs)) (word xs) (done xs.length) := by
  have all := series xs xs 0
  rw [Nat.zero_add] at all
  exact ((setup xs).trans all).trans (success xs xs.length)

theorem accepted (xs : List Bool) : Accepted (program xs) :=
  ⟨screened xs,(complete xs).closed (by rfl) (o := .normal 0) rfl⟩

theorem exact (xs : List Bool) (w : List Event) (o : Outcome) :
    Walk (program xs) .all (initial (program xs)) w (.final o) ↔
      w = word xs ∧ o = .normal 0 :=
  (complete xs).exact rfl

theorem two_failures :
    Walk (program [true,false]) .all (initial (program [true,false]))
      (initialEvents ++ [.reserved address 1,.retired address 1,
        .reserved address 2,.retired address 2] ++ finalEvents 2) (.final (.normal 0)) :=
  (complete [true,false]).path

end Theseus.CoreLife.Repair
