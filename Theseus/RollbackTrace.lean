import Theseus.MemberRollback

/-! Lifetime observations on *transitions*, not on generated cleanup lists.
Only owned record adoption and named automatic destructor entry are in the
projection. Identity includes the address and the block's lifetime generation.
The parent address is kept separately as a guard on the construction trace. -/

namespace Theseus.RollbackTrace

structure Ticket where
  addr : Addr
  generation : Nat
  dtor : String
  deriving Repr, DecidableEq

def Ticket.instr (x : Ticket) : Instr := .destroy x.dtor (.loc x.addr)

def Ticket.Eligible (x : Ticket) (m : Memory) : Prop :=
  ∃ b, m.blocks[x.addr.block]? = some (some b) ∧ b.storage = .member ∧ b.phase = .live ∧
    b.generation = x.generation ∧ b.destructor = some x.dtor ∧ x.dtor.isEmpty = false ∧
    x.addr.block ≠ 0

def Ready (m : Memory) (xs : List Ticket) : Prop := ∀ t ∈ xs, t.Eligible m

inductive Event where
  | adopted (t : Ticket)
  | entered (t : Ticket)
  deriving Repr, DecidableEq

def observe : State → State → List Event
  | .live (.initField _ _ f :: _) (.loc a :: _) _, .live _ _ out =>
    match f.isRef, f.ty, out.blocks[a.block]? with
    | false, .record _, some (some b) =>
      match b.destructor with
      | some d => [.adopted ⟨a, b.generation, d⟩]
      | none => []
    | _, _, _ => []
  | .live (.destroy d (.loc a) :: _) _ m, .live _ _ out =>
    match m.blocks[a.block]?, out.blocks[a.block]? with
    | some (some b), some (some c) =>
      if !d.isEmpty && b.phase == .live && c.phase == .destroying then
        [.entered ⟨a, b.generation, d⟩]
      else []
    | _, _ => []
  | _, _ => []

inductive Walk (p : Program) (mode : Policy) : State → List Event → State → Prop where
  | refl : Walk p mode s [] s
  | cons : Step p mode s t → Walk p mode t w u → Walk p mode s (observe s t ++ w) u

variable {p : Program} {mode : Policy} {s t u : State} {v w : List Event}

theorem Walk.reaches (h : Walk p mode s w t) : Reaches p mode s t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih => exact .cons h ih

theorem Walk.trans (h : Walk p mode s v t) (rest : Walk p mode t w u) :
    Walk p mode s (v ++ w) u := by
  induction h with
  | refl => exact rest
  | cons h _ ih => rw [List.append_assoc]; exact .cons h (ih rest)

theorem Walk.single (h : Step p mode s t) : Walk p mode s (observe s t) t := by
  simpa using Walk.cons h Walk.refl

end Theseus.RollbackTrace
