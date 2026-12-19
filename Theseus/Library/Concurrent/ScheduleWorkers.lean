import Theseus.Library.Concurrent.Scheduler

/-! One preference grants one intervention: invoke, acquire, execute
the protected instructions through unlock, or report the saved result.
A blocked or finished worker yields to its peer. -/
namespace Theseus.Library.Concurrent.Scheduler
variable {O A : Type} {p : Program} {c : Source O A}

/-- A mismatch in secondary observations fails a run. It never filters
out one candidate while accepting other branches. -/
abbrev Check (O A : Type) := O → Int → A → Int → Bool

def release (mode : Policy) (check : Check O A) (t : Bool) (op : O) :
    Nat → (s : Pool O A) → Reached p c (.running s) → s.owner = some t →
      (s.workers t).pc = .wait op → Option (List (Running p c))
  | 0, _, _, _, _ => none
  | n+1, s, h, owner, wait =>
    match current : s.current with
    | .live [] [v] m =>
      match observe : c.observe t op v m with
      | none => none
      | some (a,x) =>
        if check op (s.workers t).last a x then
          some [⟨_,h.snoc (.running (.unlock owner wait current observe))⟩]
        else none
    | .live (_ :: _) _ _ =>
      branch (next p mode s.current) fun u =>
        release mode check t op n (s.access t u.val)
          (h.snoc (.running (.instruction owner current u.property))) owner wait
    | _ => none

def runnable (s : Pool O A) (t : Bool) : Bool :=
  let w := s.workers t
  match w.pc with
  | .idle => !w.todo.isEmpty
  | .reply _ => true
  | .wait _ => s.owner != some (!t)

def grant (mode : Policy) (check : Check O A) (fuel : Nat)
    (x : Running p c) (t : Bool) : Option (List (Running p c)) :=
  let s := x.val
  if active : s.round.stage t = .active then
    match pc : (s.workers t).pc with
    | .idle =>
      match todo : (s.workers t).todo with
      | [] => none
      | _ :: _ => some [⟨_,x.property.snoc (.running (.call active pc todo))⟩]
    | .reply _ => some [⟨_,x.property.snoc (.running (.ret active pc))⟩]
    | .wait op =>
      match own : s.owner with
      | none =>
        match current : s.current with
        | .live [] [] _ => some [⟨_,x.property.snoc (.running (.lock active pc own current))⟩]
        | _ => none
      | some u =>
        if eq : u = t then release mode check t op fuel s x.property (eq ▸ own) pc else none
  else none

def voters (s : Pool O A) (pick : Option Bool) : List Bool :=
  match pick with
  | some t => [if runnable s t then t else !t]
  | none => [false,true].filter (runnable s)

def play (mode : Policy) (check : Check O A) (fuel : Nat) :
    List (Option Bool) → Running p c → Option (List (Result p c))
  | [], x => close mode fuel x
  | pick :: picks, x =>
    branch (voters x.val pick) fun t => do
      let ys ← grant mode check fuel x t
      branch ys (play mode check fuel picks)

def run (p : Program) (c : Source O A) (mode : Policy) (check : Check O A)
    (fuel : Nat) (picks : List (Option Bool)) : Option (List (Result p c)) := do
  let start : Reached p c (.setup c.setup) := Path.refl.snoc (.boot .block)
  let xs ← prepare mode fuel c.setup start
  branch xs (play mode check fuel picks)

end Theseus.Library.Concurrent.Scheduler
