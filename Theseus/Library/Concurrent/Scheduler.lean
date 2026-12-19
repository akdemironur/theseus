import Theseus.Library.Concurrent.Machine
import Theseus.Explore

/-! Executable intervention points in the concurrent machine. Every
successful answer carries a path from the real entry shape. Ordinary
instructions are selected by the fixed interpreter or by the complete
successor list at that state. Any malformed state or exhaustion of the
per-segment fuel fails the entire run. -/
namespace Theseus.Library.Concurrent.Scheduler
variable {O A : Type}

abbrev Reached (p : Program) (c : Source O A) (x : Machine O A) :=
  Path p c (.boot c.main) x

abbrev Running (p : Program) (c : Source O A) :=
  {s : Pool O A // Reached p c (.running s)}

structure Result (p : Program) (c : Source O A) where
  log : Log O A
  events : List Race.Event
  exit : Int
  path : Reached p c (.finish log events (.final (.normal exit)))

def branch {α β : Type} (xs : List α) (f : α → Option (List β)) : Option (List β) :=
  match xs with
  | [] => none
  | x :: rest => do
    let ys ← f x
    match rest with
    | [] => some ys
    | _ :: _ => return ys ++ (← branch rest f)

def next (p : Program) (mode : Policy) (s : State) : List {u : State // Step p .all s u} :=
  match mode with
  | .fixed =>
    match h : step p s with
    | none => []
    | some (_,u) => [⟨u,step_sound h⟩]
  | .all => ((successors p (choiceArity p s) s).1.attach).map
      fun u => ⟨u.val,successors_sound _ _ _ _ u.property⟩

/-- The executable list includes every ordinary transition of the
chosen mode, including alternate argument orders. -/
theorem next_iff {p : Program} {s t : State} {mode : Policy} :
    (∃ u ∈ next p mode s, u.val = t) ↔ Step p mode s t := by
  cases mode with
  | fixed =>
    constructor
    · rintro ⟨u,h,rfl⟩
      simp only [next] at h
      split at h
      · cases h
      · obtain rfl := List.mem_singleton.mp h
        exact step_sound (by assumption)
    · intro h
      obtain ⟨l,eq⟩ := step_complete h
      simp only [next]
      split
      · rename_i missing; cases missing.symm.trans eq
      · rename_i result
        cases result.symm.trans eq
        exact ⟨_,List.mem_cons_self,rfl⟩
  | all =>
    constructor
    · rintro ⟨u,_,rfl⟩
      exact u.property
    · intro h
      have mem := successors_complete p (choiceArity p s) s t
        (by simp [successors,Nat.le_max_right]) h
      exact ⟨_,List.mem_map.mpr ⟨⟨t,mem⟩,List.mem_attach _ _,rfl⟩,rfl⟩

variable {p : Program} {c : Source O A}

def prepare (mode : Policy) : Nat → (x : State) → Reached p c (.setup x) →
    Option (List (Running p c))
  | _, .live [] [] _m, h =>
    let ready := h.snoc .ready
    let left := ready.snoc (.running (.start .left))
    some [⟨_,left.snoc (.running (.start .right))⟩]
  | n+1, .live (i :: k) vs m, h =>
    branch (next p mode (.live (i :: k) vs m)) fun u =>
      prepare mode n u.val (h.snoc (.prepare u.property))
  | _, _, _ => none

def finish (mode : Policy) (log : Log O A) (es : List Race.Event) :
    Nat → (x : State) → Reached p c (.finish log es x) → Option (List (Result p c))
  | _, .final (.normal n), h => some [⟨log,es,n,h⟩]
  | n+1, .live k vs m, h =>
    branch (next p mode (.live k vs m)) fun u => finish mode log es n u.val (h.snoc (.finish u.property))
  | _, _, _ => none

def done (w : Worker O A) : Bool :=
  match w.pc with | .idle => w.todo.isEmpty | _ => false

theorem done_complete {w : Worker O A} (h : done w = true) : w.complete := by
  unfold done at h
  split at h
  · exact ⟨by assumption,List.isEmpty_iff.mp h⟩
  · contradiction

def close (mode : Policy) (fuel : Nat) (x : Running p c) : Option (List (Result p c)) :=
  let s := x.val
  if hr : s.round = .both then
    if ha : done (s.workers false) then
      if hb : done (s.workers true) then
        if ho : s.owner = none then
          match hm : s.current with
          | .live [] [] m =>
            have r : s.round.Join false .right := hr ▸ Round.Join.left
            let a := x.property.snoc (.running (.join r (done_complete ha) (by simp [s] at ho; simp [ho])))
            let b := a.snoc (.running (.join .right (done_complete hb)
              (by change s.owner ≠ _;simp [ho])))
            finish mode _ _ fuel (c.finish m) (b.snoc (.joined rfl ho hm))
          | _ => none
        else none
      else none
    else none
  else none

end Theseus.Library.Concurrent.Scheduler
