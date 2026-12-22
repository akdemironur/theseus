import Theseus.Framework.PhysicalWalk
import Theseus.Library.IntList.Effects

/-! A net edit certificate for the public part of a reversal. Temporaries
are private throughout the call. Their tombstones appear at return. -/
noncomputable section

namespace Theseus.Tests.InferTurn
open Framework.Physical Logic Logic.Indexed Library Library.IntList

/-- A non-reclaiming call may update a cell only in its write footprint.
Reads still require actual initialized slots in Edits. -/
def permits (W : Nat → Prop) : Atom → Prop
  | .write a _ => W a.block
  | .release _ => False
  | _ => True

def within (W : Nat → Prop) (ops : List Atom) := ∀ op ∈ ops, permits W op

theorem chargeAppend (l r : List Atom) :
    spent (l ++ r) = spent l + spent r := by
  simp only [spent,List.map_append,List.sum_append]

/-- This bridge applies to any non-reclaiming Edits, including repeated
writes to one block. Slot witnesses are used at the current store. -/
theorem changed {m out : Memory} {ops : List Atom} {W : Nat → Prop}
    (run : Edits m out ops) (ok : within W ops) :
    Changes m out (spent ops) W := by
  induction run with
  | read => exact Changes.refl _ _
  | @write u a b g t v w slot _ =>
    exact Changes.write slot w (ok _ List.mem_cons_self)
  | release => exact False.elim (ok _ List.mem_cons_self)
  | spend u n =>
    have fee : spent [.spend n] = n := by simp [spent]
    rw [fee]
    exact Changes.holes u n W
  | thenDo _ _ left right =>
    rw [chargeAppend]
    exact (left (fun x h => ok x (List.mem_append.mpr (.inl h)))).trans
      (right (fun x h => ok x (List.mem_append.mpr (.inr h))))

/-- The receiver and all nodes in the representation use generation zero.
The table contains one guard and a selected body's local effects only. -/
def table (s : Site) : Table Unit Node where
  rows _ xs := match xs with
    | [] => [⟨[.read s.field 0],none⟩]
    | n::_ => [⟨[.read s.field 0],some
        ([.read s.field 0,.read n.next 0,.write s.field 0,.write n.next 0,.spend 1],0)⟩]
  update _ _ _ _ := ()

def step (s : Site) (n : Node) : List Atom :=
  [.read s.field 0,.read s.field 0,.read n.next 0,.write s.field 0,.write n.next 0]

def trace (s : Site) : List Node → List Atom
  | [] => [.read s.field 0]
  | n::xs => step s n ++ (.spend 1 :: trace s xs)

theorem summary (s : Site) (xs : List Node) :
    (table s).script () xs = some (trace s xs) ∧ (table s).cost () xs = some xs.length := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons n xs ih =>
    constructor
    · rw [Table.script]
      change ((table s).script () xs).map ((step s n ++ [.spend 1]) ++ ·) = _
      rw [ih.1]
      rfl
    · rw [Table.cost]
      change ((table s).cost () xs).map (1 + ·) = _
      rw [ih.2,Option.map_some,List.length_cons,Nat.add_comm]

theorem fee (s : Site) (xs : List Node) : spent (trace s xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [trace,chargeAppend,List.length_cons]
    have zero : spent (step s n) = 0 := rfl
    have charge (ops : List Atom) : spent (.spend 1 :: ops) = 1 + spent ops := by
      simp [spent]
    rw [zero,Nat.zero_add,charge,ih,Nat.add_comm]

/-- Retain public edits in order. A spent index is charged once, in
the final padding of stitch, which does not include temporary locals. -/
def visible : List Atom → List Atom
  | [] => []
  | .spend _::tail => visible tail
  | x::tail => x::visible tail

def exposed (s : Site) (xs : List Node) : List Atom :=
  visible (trace s xs) ++ [.write s.field 0]

theorem emptyOps (s : Site) : exposed s [] = [.read s.field 0,.write s.field 0] := rfl

theorem moreOps (s : Site) (n : Node) (xs : List Node) :
    exposed s (n::xs) = step s n ++ exposed s xs := rfl

theorem noExtra (s : Site) (xs : List Node) : spent (exposed s xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    rw [moreOps,chargeAppend,ih]
    rfl

theorem bounded (s : Site) (xs : List Node) : within (footprint s xs) (exposed s xs) := by
  induction xs with
  | nil =>
    intro x mem
    rw [emptyOps] at mem
    rcases List.mem_cons.mp mem with rfl|h
    · trivial
    · obtain rfl := List.mem_singleton.mp h
      exact Or.inl s.ownsField
  | cons n xs ih =>
    rw [moreOps]
    intro op mem
    rcases List.mem_append.mp mem with here|later
    · simp only [step,List.mem_cons,List.not_mem_nil,or_false] at here
      rcases here with rfl|rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · exact Or.inl s.ownsField
      · exact Or.inr (inside_cons.mpr (.inl n.ownsNext))
    · have tail := ih op later
      cases op with
      | write a g =>
        change footprint s xs a.block at tail
        change footprint s (n::xs) a.block
        unfold footprint at tail ⊢
        exact tail.imp_right fun own => inside_cons.mpr (.inr own)
      | _ => exact tail

variable {m : Memory} {s : Site} {xs ys : List Node}

/-- The node link read precedes the head write. The link write must
justify its slot in the new store after that write. -/
theorem updates (h : Turn m s xs ys) :
    Edits m (stitch m s xs ys) (exposed s xs) := by
  induction xs generalizing m ys with
  | nil =>
    rw [stitch,emptyOps]
    exact (Edits.read h.pending.field (by intro e; cases e)).thenDo
      (Edits.write (w := .ptr (top ys)) h.pending.field trivial)
  | cons n xs ih =>
    rw [stitch,moreOps]
    have head := Edits.read h.pending.headSlot (by intro e; cases e)
    have link := Edits.read h.pending.first.next (by intro e; cases e)
    have advanceHead := Edits.write (w := .ptr (top xs)) h.pending.headSlot trivial
    have redirect := Edits.write (w := .ptr (top ys)) h.pending.held.next trivial
    exact (head.thenDo (head.thenDo (link.thenDo (advanceHead.thenDo redirect)))).thenDo
      (ih h.step)

def finish (s : Site) (ops : List Atom) : List Atom :=
  (visible ops ++ [.write s.field 0]) ++ [.spend (spent ops + 2)]

def predict (s : Site) (xs : List Node) :=
  ((table s).script () xs).map (finish s)

structure Certified (m : Memory) (s : Site) (xs : List Node) (ops : List Atom) : Prop where
  planned : predict s xs = some ops
  run : Edits m (reversed m s xs) ops
  covers : within (footprint s xs) ops
  exactCost : spent ops = xs.length + 2

theorem project (h : Ready m s xs) : ∃ ops, Certified m s xs ops := by
  refine ⟨exposed s xs ++ [.spend (xs.length + 2)],⟨?_,
    (updates h.turn).thenDo (Edits.spend _ _),?_,?_⟩⟩
  · unfold predict
    rw [(summary s xs).1,Option.map_some,finish,fee]
    rfl
  · intro op mem
    rcases List.mem_append.mp mem with kept|last
    · exact bounded s xs op kept
    · obtain rfl := List.mem_singleton.mp last
      trivial
  · rw [chargeAppend,noExtra,Nat.zero_add]
    simp [spent]

theorem effect (h : Ready m s xs) :
    Effect m (reversed m s xs) s xs .reverse := by
  obtain ⟨ops,cert⟩ := project h
  have ch := changed cert.run cert.covers
  rw [cert.exactCost] at ch
  exact Effect.unchanged ch (fun _ e => e)

theorem preserve (h : Ready m s xs) {ops : List Atom} (chosen : predict s xs = some ops)
    (p : Projection) (away : p.blocked ops = false) : p.Kept m (reversed m s xs) := by
  obtain ⟨_,cert⟩ := project h
  cases Option.some.inj (chosen.symm.trans cert.planned)
  exact cert.run.frame.protect _ away

theorem underpaid (h : Ready m s xs) {ops : List Atom} (chosen : predict s xs = some ops) :
    spent ops ≠ xs.length + 1 := by
  obtain ⟨_,cert⟩ := project h
  rw [Option.some.inj (chosen.symm.trans cert.planned),cert.exactCost]
  omega

theorem missingReceiver (s : Site) (xs : List Node) (W : Nat → Prop)
    (missing : ¬ W s.field.block) {ops : List Atom} (chosen : predict s xs = some ops) :
    ¬ within W ops := by
  unfold predict at chosen
  rw [(summary s xs).1,Option.map_some] at chosen
  cases Option.some.inj chosen
  intro ok
  exact missing (ok (.write s.field 0) (by simp [finish]))

/-- Changing the generation of just the final store is impossible,
even with an arbitrary sequence of edits before it. -/
theorem staleGeneration (h : Ready m s xs) {out : Memory} (prefixOps : List Atom) (n : Nat) :
    ¬ Edits m out (prefixOps ++ [.write s.field (n+1),.spend (xs.length+2)]) := by
  intro proof
  obtain ⟨b,seen,gen⟩ := proof.support (a := s.field) (g := n+1)
    (.inr (by simp [writes]))
  have eq := Option.some.inj (Option.some.inj (seen.symm.trans h.field.present))
  rw [eq,h.field.gen] at gen
  omega

theorem reclaimForbidden (W : Nat → Prop) (j : Nat) :
    ¬ within W [.release j] := fun ok => ok _ List.mem_cons_self

end Theseus.Tests.InferTurn
