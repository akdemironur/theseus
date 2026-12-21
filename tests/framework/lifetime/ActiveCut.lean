import CompositionMode
import Theseus.Library.Recovery.Body

namespace Composition.ActiveCut
open Theseus Logic Framework Framework.Failure Framework.LifetimeComposition
open RollbackTrace Library.Recovery
open scoped CoreLife.Validator

def inner : Ticket := ⟨⟨4,0⟩,0,"_ZN5InnerD1Ev"⟩
def outer : Ticket := ⟨⟨3,0⟩,0,"_ZN5OuterD1Ev"⟩
def parent : Addr := ⟨2,0⟩
def cell : Addr := ⟨1,0⟩
def rest (ex : ExceptionObject) (k : Code) : Code :=
  .endObject (.loc parent) :: .propagate ex :: k

/-- A prefix is admitted only for singleton successor sets from the
    existing unrestricted machine. The list of observations is exact. -/
def prefixAt (p : Program) : Nat → State → Option (Word × State)
  | 0, s => some ([],s)
  | _+1, .final _ => none
  | n+1, s => do
      let [t] := CoreLife.outgoing p s | none
      let (w,u) ← prefixAt p n t
      return (observe s t ++ w,u)

theorem prefixAt.sound {p : Program} {n : Nat} {s t : State} {w : Word}
    (h : prefixAt p n s = some (w,t)) : Segment p s t w := by
  induction n generalizing s w with
  | zero => cases h; exact .refl
  | succ n ih =>
    cases s with
    | final => contradiction
    | live k vs m =>
      simp only [prefixAt] at h
      split at h <;> try contradiction
      rename_i u step
      cases eq : prefixAt p n u with
      | none => rw [eq] at h; contradiction
      | some pair =>
        obtain ⟨v,last⟩ := pair
        rw [eq] at h
        cases h
        exact (Segment.one step rfl).trans (ih eq)

structure Cursor where
  ex : ExceptionObject
  k : Code
  vs : Stack
  m : Memory

private def extract : Option Cursor := do
  let (_, .live (_ :: _ :: _ :: .propagate ex :: k) vs m) ← prefixAt body 64 (initial body)
    | none
  return ⟨ex,k,vs,m⟩

def q : Cursor := extract.get (by lifetime_eq)
def waitingCode := outer.instr :: rest q.ex q.k

theorem queued :
    Segment body (initial body) (.live (inner.instr :: waitingCode) q.vs q.m)
      [.adopted outer,.adopted inner] :=
  prefixAt.sound (n := 64) (by lifetime_eq)

def dtor := Framework.checked (Framework.definition body inner.dtor) rfl
def receiver := q.m.blocks[inner.addr.block]?.join.get (by lifetime_eq)
def running := destroying q.m inner.addr receiver
def slot := running.enter.blocks[cell.block]?.join.get (by lifetime_eq)
def effect := (putInt running.enter cell slot 8).leave
def afterInner := effect.leave.finishDestruction (.loc inner.addr)

theorem entered :
    Segment body (.live (inner.instr :: waitingCode) q.vs q.m)
      (.live (.exec dtor.fn.body :: .endCall dtor.key .void ::
        .drop :: .destroyMembers (.loc inner.addr) :: waitingCode) q.vs running) [.entered inner] :=
  Segment.one (by lifetime_eq) (by lifetime_eq)

theorem writeInner : Exec body dtor.fn.body running effect := by
  cpp_member_body

theorem retained :
    q.m.load (.loc cell) = .ok (.num 5) ∧ effect.load (.loc cell) = .ok (.num 8) ∧
    effect.load q.ex.loc = .ok (.num 7) ∧
    effect.blocks[inner.addr.block]? = some (some {receiver with phase := .destroying}) ∧
    effect.blocks[outer.addr.block]? = q.m.blocks[outer.addr.block]? := by
  repeat' first | apply And.intro | lifetime_eq

end Composition.ActiveCut
