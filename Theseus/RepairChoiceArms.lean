import Theseus.RepairChoicePath

namespace Theseus.CoreLife.Repair.Choice
open Ledger
open scoped Theseus.CoreLife.Repair Theseus.CoreLife.Repair.Choice

set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

def updated : Block :=
  {counterBlock with cells := Std.TreeMap.ofList [(0,Value.num 2)]}

def invokePoint (g : Nat) (left : Bool) : Point :=
  let order := if left then [0,1] else [1,0]
  ⟨.live (.construct obj name order :: waiting) [.num 1,.num 0]
    ⟨#[none,some (object g .reserved),some updated,none,some exceptionBlock],
      [{},lexicalScope,{}]⟩, root g .reserved⟩

/-- The exception raised by the constructor follows its three parameter
slots, the receiver and both explicit parameters. -/
def innerEx : Addr := ⟨outerEx.block + ctor.params.length + 1,0⟩
def innerBlock : Block :=
  {exceptionBlock with cells := Std.TreeMap.ofList [(0,Value.num 9)]}

def atRepair (g : Nat) : Point :=
  ⟨.live (.exec repair :: .leave :: .endCatch ⟨.int,.loc innerEx⟩ :: continuation) []
    ⟨#[none,some (object g .ended),some updated,none,some exceptionBlock,
      none,none,none,some innerBlock], [{},{},lexicalScope,{}]⟩,root g .ended⟩

private theorem beginReplacement (g : Nat) :
    replay (root g .reserved) [.started address g] = some (root g .constructing) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

private theorem publication (g : Nat) :
    replay (root g .constructing) [.published address g] = some (root g .live) := by
  simp [replay,root,ticket,post,advance,Event.entry,Book.focus,locate]

private theorem implicitEntry (g : Nat) :
    replay (root (g+1) .live) [.automatic (ticket (g+1))] = some (after (g+1)) := by
  simp [replay,root,after,ticket,post,advance,Event.entry]

private theorem retiredAfter (g : Nat) :
    replay (after g) [.retired address g] = some (after g) := by local_eq

private theorem event {p : Program} {s : State} {b d : Book} {e : Event}
    {w : List Event} {y : Point} (next : replay b [e] = some d)
    (live : (match s with | .live .. => true | _ => false) = true)
    (ok : site b s = true) (present : valid b s = true)
    (only : outgoing p s = [target p s]) (frame : edit s (target p s) = true)
    (obs : observe s (target p s) = [e])
    (tail : Straight p ⟨target p s,d⟩ w y) :
    Straight p ⟨s,b⟩ (e :: w) y :=
  Straight.front live ok present only frame obs next tail

local macro "fire" e:term : tactic =>
  `(tactic| (repeat choiceSilent
             refine event $e ?_ ?_ ?_ ?_ ?_ ?_ ?_
             · local_eq
             · local_eq
             · first | local_eq | (apply atRoot; local_eq)
             · local_eq
             · local_eq
             · local_eq))

/-- The stack has 1 over 0 in either case. The order vector determines
which parameter receives 1. Both increments have changed i before entry. -/
theorem arguments_handler (body : Stmt) (g : Nat) (left : Bool) :
    Straight (withHandler body) (arm g left) [] (invokePoint g left) := by
  unfold arm
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent

theorem arguments (xs : List Bool) (g : Nat) (left : Bool) :
    Straight (input xs) (arm g left) [] (invokePoint g left) :=
  arguments_handler (steps xs) g left

theorem failCtor_handler (body : Stmt) (g : Nat) :
    Straight (withHandler body) (invokePoint (g+1) false)
      [.started address (g+1),.retired address (g+1)] (atRepair (g+1)) := by
  unfold invokePoint
  fire (beginReplacement _)
  fire (retire _ _ (.inr rfl))
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent

theorem failCtor (xs : List Bool) (g : Nat) :
    Straight (input xs) (invokePoint (g+1) false)
      [.started address (g+1),.retired address (g+1)] (atRepair (g+1)) :=
  failCtor_handler (steps xs) g

def successEvents (g : Nat) : List Event :=
  [.started address (g+1),.published address (g+1),
    .automatic (ticket (g+1)),.retired address (g+1)]

def repaired (g : Nat) : Point := ⟨.final (.normal 1), after (g+2)⟩

theorem succeed_handler (body : Stmt) (g : Nat) :
    Straight (withHandler body) (invokePoint (g+1) true) (successEvents g) (done g) := by
  unfold invokePoint successEvents
  fire (beginReplacement _)
  fire (publication _)
  fire (implicitEntry _)
  fire (retiredAfter _)
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent

theorem succeed (xs : List Bool) (g : Nat) :
    Straight (input xs) (invokePoint (g+1) true) (successEvents g) (done g) :=
  succeed_handler (steps xs) g

theorem repaired_success_handler (body : Stmt) (g : Nat) :
    Straight (withHandler body) (atRepair (g+1)) (finalEvents (g+1)) (repaired g) := by
  unfold atRepair finalEvents
  fire (reserve _)
  fire (beginReplacement _)
  fire (publication _)
  fire (implicitEntry _)
  fire (retiredAfter _)
  repeat first | (refine arrived ?_ ?_ <;> local_eq) | choiceSilent

theorem repaired_success (xs : List Bool) (g : Nat) :
    Straight (input xs) (atRepair (g+1)) (finalEvents (g+1)) (repaired g) :=
  repaired_success_handler (steps xs) g

end Theseus.CoreLife.Repair.Choice
