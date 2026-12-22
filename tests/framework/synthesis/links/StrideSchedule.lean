import StrideInstall
import Theseus.Framework.Physical

/-! One two-read check at entry. Each successful loop body writes the
    actual cursor cell and the next guard reads both cells again. The
    read-only limit is preserved even over many updates. -/
namespace Theseus.Tests.StrideSchedule
open Logic Logic.Indexed PropagationStride Framework.Physical InferStride

def check (d : Domain) : List Atom := [.read d.cursor d.generation,.read d.target d.epoch]

def script (d : Domain) : Nat → List Atom
  | 0 => check d
  | n+1 => script d n ++ ([.write d.cursor d.generation] ++ check d)

def inside (d : Domain) : Atom → Prop
  | .read .. => True
  | .write a g => a = d.cursor ∧ g = d.generation
  | _ => False

def permitted (d : Domain) (xs : List Atom) := ∀ op ∈ xs, inside d op

variable {m u out : Memory} {d : Domain} {n : Nat} {b : Block} {x : Int} {xs : List Atom}

theorem initial (s : Slots d x m) : Edits m m (check d) :=
  (Edits.read s.cursor.choose_spec (by simp)).thenDo (Edits.read s.limit.choose_spec (by simp))

theorem push (past : Edits m u (script d n))
    (slot : Slot u d.cursor b d.generation .int .live (.num x))
    (after : Slots d (x+3) (put u d.cursor b (.num (x+3)))) :
    Edits m (put u d.cursor b (.num (x+3))) (script d (n+1)) :=
  past.thenDo ((Edits.write (w := .num (x+3)) slot trivial).thenDo (initial after))

theorem onlyCursor (d : Domain) (n : Nat) : permitted d (script d n) := by
  induction n with
  | zero => simp [permitted,script,check,inside]
  | succ n ih =>
    intro op member
    rw [script] at member
    rcases List.mem_append.mp member with left|right
    · exact ih op left
    · simp only [check,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at right
      rcases right with rfl|(rfl|rfl) <;> simp [inside]

theorem changes (proof : Edits m out xs) (ok : permitted d xs) :
    Changes m out 0 (· = d.cursor.block) := by
  induction proof with
  | read => exact Changes.refl _ _
  | @write m a b g t v w slot _ =>
    have eq : a = d.cursor ∧ g = d.generation := ok _ List.mem_cons_self
    exact Changes.write slot w (congrArg Addr.block eq.1)
  | release => exact False.elim (ok _ List.mem_cons_self)
  | spend => exact False.elim (ok _ List.mem_cons_self)
  | thenDo _ _ one two =>
    exact (one (fun x h => ok x (List.mem_append.mpr (.inl h)))).trans
      (two (fun x h => ok x (List.mem_append.mpr (.inr h))))

theorem unchanged {a : Addr} (ne : cellKey d.cursor ≠ cellKey a) (n : Nat) :
    (Projection.cell a).blocked (script d n) = false := by
  have diff : a ≠ d.cursor := fun eq => ne (congrArg cellKey eq.symm)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [script,Projection.append,ih]
    simp [check,Projection.blocked,writes,Framework.Physical.released,diff]

theorem frame (proof : Edits m out (script d n)) : Frame d m out := by
  have fixed := changes proof (onlyCursor d n)
  refine ⟨fixed,?_⟩
  intro key entry ne h
  cases h with
  | element slot =>
    obtain ⟨_,ok⟩ := proof.frame.protect _ (unchanged ne n) slot
    exact .element ok
  | @allocation j b kind t size a =>
    obtain ⟨cells,kept⟩ := fixed.shape j b a.present
    exact .allocation (b := {b with cells}) ⟨a.nz,kept,a.storage,a.ty,a.extent⟩

def ledger : Ledger where
  valid d n m out := Edits m out (script d n)
  start := initial
  next := push
  finish := frame

theorem accounting (d : Domain) (n : Nat) :
    (writes (script d n)).length = n ∧ (reads (script d n)).length = 2*(n+1) ∧
    spent (script d n) = 0 ∧ Framework.Physical.released (script d n) = [] := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [script,check,writes,reads,spent,Framework.Physical.released,List.filterMap_append,
      List.map_append,List.sum_append,List.length_append] at ih ⊢
    obtain ⟨w,r,t,e⟩ := ih
    rw [w,r,t,e]
    simp
    omega

#print axioms frame
#print axioms accounting
end Theseus.Tests.StrideSchedule
