import EqualA
import Accumulator
import Theseus.Framework.GuardedMode

/-! Reuse the original physical one-field layout. The field now contains
the remaining capacity, and all executable method evidence is fresh. -/
noncomputable section
namespace Accumulator.Equal
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed Theseus.Library
open Iris Iris.BI
local bi (IProp CppGF)

def ctor := cpp_select%
  (select Pair.equalA_declarations (.constructor "Accumulator") (some "void (int) noexcept"))
def advance := cpp_select%
  (select Pair.equalA_declarations (.method "Accumulator" "advance") (some "bool () noexcept"))
def get := cpp_select%
  (select Pair.equalA_declarations (.method "Accumulator" "get") (some "int () const noexcept"))
def capacity := cpp_select% (field Pair.equalA_declarations "Accumulator" "remaining")

theorem layout :
    Pair.equalA.records[0]? = some capacity.layout.record ∧ capacity.slot = 0 ∧
    capacity.layout.record.fields = [capacity.field] ∧ capacity.field = valueDef.field ∧
    capacity.layout.record.dtor = none ∧
    Memory.layout Pair.equalA.records (Pair.equalA.records.length+1) [capacity.field] =
      .ok ⟨4,4,[(0,4)]⟩ ∧
    Pair.equalA.funcs[0]? = some ctor.fn ∧ Pair.equalA.funcs[1]? = some advance.fn ∧
    Pair.equalA.funcs[2]? = some get.fn :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def remaining (n : Int) := 10 - n
def spend (r : Int) := if r = 0 then r else r - 1
def answer (r : Int) := if r = 0 then Value.num 0 else Value.num 1

def view : View Site := { concrete with own := fun γ s n => own γ s (remaining n) }

theorem accepts {n : Int} (h : Bound n) : Bound (remaining n) := by
  unfold Bound remaining at *
  omega

theorem reflects (n : Int) :
    spend (remaining n) = remaining (next n) ∧ answer (remaining n) = response n ∧
    (remaining n = 0 ↔ n = 10) ∧ 10 - remaining n = n := by
  unfold spend remaining next answer response
  by_cases h : n = 10
  · subst n; exact ⟨rfl,rfl,by decide,rfl⟩
  have nz : 10 - n ≠ 0 := by omega
  simp only [h,nz,↓reduceIte]
  exact ⟨by omega,trivial,by simp,by omega⟩

variable {p : Program} {m : Memory} {s : Site} {n r : Int}

theorem located (h : Ready m s r) :
    Located m cls s.loc .none capacity.field.id s.field (s.storage m) 0 .int (.num r) := by
  rw [layout.2.2.2.1]
  exact ⟨ReceiverField.inside (member := ⟨valueDef.field.id,false,some s.field,0⟩)
    h.direct rfl rfl trivial,h.slot,by simp⟩

def done (m : Memory) (s : Site) (r : Int) :=
  Method.padded (if r = 0 then m else put m s.field (s.storage m) (.num (r-1))) 1

theorem run (link : Header.Linked Pair.equalA p) (h : Ready m s r) (bound : Bound r) :
    MethodRun (advance.link link) s.loc .none m (done m s r) (answer r) := by
  have field := located h
  by_cases empty : r = 0
  · subst r
    simp only [answer,done,↓reduceIte]
    cpp_guard_invoke h.direct
    cpp_guard_run
  · simp only [answer,done,empty,↓reduceIte]
    cpp_guard_invoke h.direct
    apply Guarded.allow
    · exact methodBinary field.read (methodLiteral (x := 0) rfl) rfl rfl rfl rfl rfl
        (methodNe empty)
    exact Guarded.last (field.decrease rfl (by unfold Fits; unfold Bound at bound; omega) rfl)
      Eval.lit

theorem observe (link : Header.Linked Pair.equalA p) (h : Ready m s r) (bound : Bound r) :
    MethodRun (get.link link) s.loc .none m (Method.padded m 1) (.num (10-r)) := by
  cpp_guard_invoke h.direct
  exact Guarded.ret (methodBinary (methodLiteral (x := 10) rfl) (located h).read
    rfl rfl rfl rfl rfl (arithmetic_int (by unfold Fits; unfold Bound at bound; omega)))

theorem changed (h : Ready m s r) :
    Changes m (done m s r) 1 (fun j => r ≠ 0 ∧ j = s.member) := by
  unfold done
  split
  · exact Changes.holes m 1 _
  · rename_i nz
    exact (Changes.write (W := fun j => r ≠ 0 ∧ j = s.member) h.slot (.num (r-1))
      ⟨nz,rfl⟩).trans (Changes.holes _ _ _)

private theorem pad {γ : GName} (rt : m.constantFloor = none) :
    heap γ m ⊢ heap γ (Method.padded m 1) :=
  heap.transport (fun _ _ hb =>
    (Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose 1).trans hb) rt

theorem update (γ : GName) (h : Ready m s r) :
    heap γ m ∗ own γ s r ⊢ |==> (heap γ (done m s r) ∗ own γ s (spend r)) := by
  unfold done spend
  by_cases empty : r = 0
  · simp only [empty,↓reduceIte]
    iintro ⟨W,X⟩
    imodintro
    iframe X
    iapply pad h.direct.runtime $$ W
  · simp only [empty,↓reduceIte,own,resources,tickets,intEntry]
    iintro ⟨W,H,M,X,-⟩
    have write := Indexed.write (γ := γ) h.slot (w := .num (r-1)) trivial
    simp only [Indexed.cell] at write
    imod write $$ [$W $X] with ⟨W,X⟩
    imodintro
    iframe H M X
    iapply pad (m := put m s.field (s.storage m) (.num (r-1))) h.direct.runtime $$ W

theorem advanceRule (link : Header.Linked Pair.equalA p) : Advance p advance.key view := by
  intro γ m s n i k vs support range ordinary room
  change Supports m s at support
  obtain ⟨write,reply,empty,_⟩ := reflects n
  dsimp only [view,concrete]
  apply Rule.inspect support.read
  intro h
  have path := run link h (accepts range) i k vs [0] (.ptr s.loc :: vs) rfl ordinary room
  rw [reply] at path
  have effect := changed h
  rw [show (fun j => remaining n ≠ 0 ∧ j = s.member) =
      (fun j => n ≠ 10 ∧ j = s.member) by simp only [ne_eq,empty]] at effect
  refine Rule.lift (exit := .value (response n)) (out := done m s (remaining n)) path ?_
  dsimp only [result,view,concrete]
  have step := update γ h
  rw [write] at step
  iintro H
  imod step $$ H with ⟨W,X⟩
  imodintro
  iframe W X
  ipureintro
  exact ⟨rfl,rfl,next_bound range,
    support.preserve effect (fun bad => Nat.ne_of_lt support.before bad.2),effect⟩

theorem getRule (link : Header.Linked Pair.equalA p) : Get p get.key view := by
  intro γ m s n i k vs support range ordinary room
  change Supports m s at support
  dsimp only [view,concrete]
  apply Rule.inspect support.read
  intro h
  have path := observe link h (accepts range) i k vs [0] (.ptr s.loc :: vs) rfl ordinary room
  rw [(reflects n).2.2.2] at path
  refine Rule.lift (exit := .value (.num n)) (out := Method.padded m 1) path ?_
  dsimp only [result,view,concrete]
  iintro ⟨W,X⟩
  imodintro
  iframe X
  isplitl [W]
  · iapply pad h.direct.runtime $$ W
  ipureintro
  have kept := Changes.holes m 1 (fun _ => False)
  exact ⟨rfl,rfl,range,support.preserve kept id,kept⟩

theorem spec (link : Header.Linked Pair.equalA p) : Spec p advance.key get.key view :=
  ⟨advanceRule link,getRule link⟩

#print axioms layout
#print axioms accepts
#print axioms reflects
#print axioms located
#print axioms run
#print axioms observe
#print axioms changed
#print axioms update
#print axioms advanceRule
#print axioms getRule
#print axioms spec

end Accumulator.Equal
