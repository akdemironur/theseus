import Theseus.RepairChoiceSyntax

namespace Theseus.CoreLife.Repair.Choice
open Ledger
open scoped Theseus.CoreLife.Repair

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

/-- The scalar follows x. The explicit destructor consumes one receiver
slot between i and the original exception. -/
def counterAddr : Addr := ⟨address.block + 1,0⟩
def outerEx : Addr := ⟨counterAddr.block + 2,0⟩
def lexicalScope : Scope :=
  {owner with names := ("i",counterAddr) :: owner.names, owned := counterAddr.block :: owner.owned}

def counterBlock : Block :=
  { storage := .auto, size := 1, ty := some .int, localDecl := some "i",
    fill := .uninit, cells := Std.TreeMap.ofList [(0,Value.num 0)] }

def heap (g : Nat) (ph : Phase) : Memory :=
  ⟨#[none,some (object g ph),some counterBlock,none,some exceptionBlock],
   [{},lexicalScope,{}]⟩

def continuation : Code :=
  [.leave,.endCatch ⟨.int,.loc outerEx⟩,.leave,.endCall "main" .int]

def enter (g : Nat) (body : Stmt) : Point :=
  ⟨.live (.exec body :: continuation) [] (heap g .ended),root g .ended⟩

def cut (g : Nat) (bs : List Bool) := enter g (steps bs)

def waiting : Code :=
  [.commitClass ptr ⟨address,"x","X","~X"⟩, .drop, .handler [(none,repair)] []] ++ continuation

def fork (g : Nat) : Point :=
  ⟨.live (.eval competing :: waiting) [] (heap g .reserved),root g .reserved⟩

def arm (g : Nat) (left : Bool) : Point :=
  let order := if left then [0,1] else [1,0]
  ⟨.live (.eval inc :: .eval inc :: .construct obj name order :: waiting) []
    (heap g .reserved),root g .reserved⟩

/-- The executable equality test on an unknown generation cannot reduce
by reflexivity. Isolate it from the concrete parts of the state. -/
theorem atRoot {s : State} {g : Nat} {ph : Phase}
    (view : valid (root g ph) s = valid (root g ph) (.live [] [] (heap g ph))) :
    valid (root g ph) s = true := by
  rw [view]
  have check : checkRoot (heap g ph) ⟨ticket g,ph,[]⟩ = true := by
    change (decide (Storage.auto = .auto ∧ ph = ph ∧ g = g ∧
      (some "x" : Option String) ≠ none ∧ "~X".isEmpty = false ∧ address.block ≠ 0) && true) = true
    simp [address]
    all_goals decide
  change (((true && (checkRoot _ _ && true)) && true) && true) = true
  rw [check]
  rfl

theorem reserve (g : Nat) : replay (root g .ended) [.reserved address (g+1)] =
    some (root (g+1) .reserved) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

theorem retire (g : Nat) (ph : Phase) (ok : ph = .reserved ∨ ph = .constructing) :
    replay (root g ph) [.retired address g] = some (root g .ended) := by
  rcases ok with rfl | rfl <;> simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

scoped macro "choiceSilent" : tactic =>
  `(tactic| (refine Straight.silent ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · local_eq
             · local_eq
             · first | local_eq | (apply atRoot; local_eq)
             · local_eq
             · local_eq
             · local_eq))

theorem setup_handler (body : Stmt) :
    Straight (withHandler body) (start (withHandler body)) initialEvents (enter 0 body) := by
  unfold start
  repeat choiceSilent
  refine Straight.front (u := [.registered (ticket 0) false])
    (d := {roots := [⟨ticket 0,.live,[]⟩]}) (w := [.explicit address 0,.retired address 0])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat choiceSilent
  refine Straight.front (u := [.explicit address 0]) (d := root 0 .destroying)
    (w := [.retired address 0]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat choiceSilent
  refine Straight.front (u := [.retired address 0]) (d := root 0 .ended)
    (w := []) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> try local_eq
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent

theorem setup (xs : List Bool) :
    Straight (input xs) (start (input xs)) initialEvents (cut 0 xs) :=
  setup_handler _

theorem failure (xs : List Bool) (g : Nat) (form : Bool) (bs : List Bool) :
    Straight (input xs) (cut g (form :: bs))
      [.reserved address (g+1),.retired address (g+1)] (cut (g+1) bs) := by
  unfold cut enter
  repeat choiceSilent
  refine Straight.front (u := [.reserved address (g+1)]) (d := root (g+1) .reserved)
    (w := [.retired address (g+1)]) (by local_eq) (by local_eq)
    (atRoot (by local_eq)) (by local_eq) (by local_eq)
    (by local_eq) (reserve g) ?_
  cases form <;> (
    repeat choiceSilent
    refine Straight.front (u := [.retired address (g+1)]) (d := root (g+1) .ended)
      (w := []) (by local_eq) (by local_eq)
      (atRoot (by local_eq)) (by local_eq) (by local_eq)
      (by local_eq) (retire _ _ (.inl rfl)) ?_
    repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent)

theorem last_attempt (body : Stmt) (g : Nat) :
    Straight (withHandler body) (enter g choose)
      [.reserved address (g+1)] (fork (g+1)) := by
  unfold enter
  repeat choiceSilent
  refine Straight.front (u := [.reserved address (g+1)]) (d := root (g+1) .reserved)
    (w := []) (by local_eq) (by local_eq) (atRoot (by local_eq))
    (by local_eq) (by local_eq) (by local_eq) (reserve _) ?_
  exact arrived (by local_eq) (by local_eq)

theorem approach (xs bs : List Bool) (g : Nat) :
    Straight (input xs) (cut g bs)
      (failedEvents g bs ++ [.reserved address (g + bs.length + 1)])
      (fork (g + bs.length + 1)) := by
  induction bs generalizing g with
  | nil =>
    exact last_attempt _ g
  | cons f bs ih =>
    rw [List.length_cons,show g + (bs.length + 1) = g+1 + bs.length by omega]
    exact (failure xs g f bs).trans (ih (g+1))

def shared (xs : List Bool) :=
  initialEvents ++ (failedEvents 0 xs ++ [.reserved address (xs.length + 1)])

theorem common (xs : List Bool) :
    Straight (input xs) (start (input xs)) (shared xs) (fork (xs.length+1)) := by
  have all := approach xs xs 0
  rw [Nat.zero_add] at all
  exact (setup xs).trans all

end Theseus.CoreLife.Repair.Choice
