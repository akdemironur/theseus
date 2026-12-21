import Theseus.Framework.Spatial
import Theseus.Framework.Occurrence

/-! Kernel-reduced extraction for the free separating fragment.
A position addresses the *current* list. Each deletion retains the
original occurrence on the selected leaf. Assertions never participate
in equality tests. -/
namespace Theseus.Framework.Separation
open Logic Iris Iris.BI
local bi (IProp CppGF)

inductive Tree where
  | unit
  | leaf (id : Occurrence)
  | pair (left right : Tree)
  deriving DecidableEq, Repr

def Tree.ids : Tree → List Occurrence
  | .unit => []
  | .leaf i => [i]
  | .pair l r => l.ids ++ r.ids

abbrev Inventory := List Occurrence
abbrev Table := Occurrence → Assertion

def pick : Nat → Inventory → Option (Occurrence × Inventory)
  | _, [] => none
  | 0, x :: xs => some (x,xs)
  | i+1, x :: xs => do
    let (y,ys) ← pick i xs
    return (y,x :: ys)

def run : List Nat → Inventory → Option (Inventory × Inventory)
  | [], xs => some ([],xs)
  | i :: is, xs => do
    let (y,ys) ← pick i xs
    let (zs,fs) ← run is ys
    return (y :: zs,fs)

theorem picked {i : Nat} {xs ys : Inventory} {y : Occurrence}
    (h : pick i xs = some (y,ys)) : xs.Perm (y :: ys) := by
  induction i generalizing xs ys with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      change some (x,xs) = _ at h
      cases h
      exact .refl _
  | succ i ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases hp : pick i xs with
      | none => simp [pick,hp] at h
      | some p =>
        obtain ⟨z,zs⟩ := p
        simp [pick,hp] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ((ih hp).cons x).trans (.swap _ _ _)

theorem selected {is : List Nat} {xs rs fs : Inventory}
    (h : run is xs = some (rs,fs)) : xs.Perm (rs ++ fs) := by
  induction is generalizing xs rs with
  | nil =>
    change some ([],xs) = _ at h
    cases h
    exact .refl _
  | cons i is ih =>
    cases hp : pick i xs with
    | none => simp [run,hp] at h
    | some p =>
      obtain ⟨y,ys⟩ := p
      cases hr : run is ys with
      | none => simp [run,hp,hr] at h
      | some r =>
        obtain ⟨zs,ws⟩ := r
        simp [run,hp,hr] at h
        obtain ⟨rfl,rfl⟩ := h
        exact (picked hp).trans ((ih hr).cons y)

structure Script where
  source : Tree
  steps : List Nat
  requests : Tree
  frame : Tree
  deriving Repr

def check (s : Script) (p q f : Tree) : Bool :=
  decide (s.source = p ∧ s.requests = q ∧ s.frame = f ∧ p.ids.Nodup) &&
  match run s.steps p.ids with
  | none => false
  | some (rs,fs) => decide (rs = q.ids ∧ fs.Perm f.ids)

structure Partition (s : Script) (p q f : Tree) : Prop where
  pinned : s.source = p ∧ s.requests = q ∧ s.frame = f
  deleted : ∃ fs, run s.steps p.ids = some (q.ids,fs) ∧ fs.Perm f.ids
  complete : p.ids.Perm (q.ids ++ f.ids)
  distinct : (q.ids ++ f.ids).Nodup

theorem partition {s : Script} {p q f : Tree} (ok : check s p q f = true) :
    Partition s p q f := by
  unfold check at ok
  obtain ⟨pins,h⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨src,req,fr,unique⟩ := of_decide_eq_true pins
  cases hr : run s.steps p.ids with
  | none => simp [hr] at h
  | some result =>
    obtain ⟨rs,fs⟩ := result
    rw [hr] at h
    obtain ⟨rfl,left⟩ : rs = q.ids ∧ fs.Perm f.ids := of_decide_eq_true h
    have all := (selected hr).trans (left.append_left q.ids)
    exact ⟨⟨src,req,fr⟩,⟨fs,hr,left⟩,all,all.nodup unique⟩

noncomputable section
variable (ρ : Table)

def pack : Inventory → Assertion
  | [] => iprop(emp)
  | i :: is => iprop(ρ i ∗ pack is)

def denote : Tree → Assertion
  | .unit => iprop(emp)
  | .leaf i => ρ i
  | .pair l r => iprop(denote l ∗ denote r)

theorem split (xs ys : Inventory) :
    pack ρ (xs ++ ys) ⊣⊢ pack ρ xs ∗ pack ρ ys := by
  induction xs with
  | nil => exact ⟨emp_sep.mpr,emp_sep.mp⟩
  | cons x xs ih =>
    constructor
    · exact (sep_mono_right ih.mp).trans sep_assoc.mpr
    · exact sep_assoc.mp.trans (sep_mono_right ih.mpr)

theorem permute {xs ys : Inventory} (h : xs.Perm ys) : pack ρ xs ⊢ pack ρ ys := by
  induction h with
  | nil => exact .rfl
  | cons _ _ ih => exact sep_mono_right ih
  | swap => exact sep_left_comm.mp
  | trans _ _ a b => exact a.trans b

theorem flatten (t : Tree) : denote ρ t ⊣⊢ pack ρ t.ids := by
  induction t with
  | unit => exact ⟨.rfl,.rfl⟩
  | leaf => exact ⟨sep_emp.mpr,sep_emp.mp⟩
  | pair l r a b =>
    constructor
    · exact (sep_mono_left a.mp).trans ((sep_mono_right b.mp).trans (split ρ l.ids r.ids).mpr)
    · exact (split ρ l.ids r.ids).mp.trans ((sep_mono_left a.mpr).trans (sep_mono_right b.mpr))

theorem sound {s : Script} {p q f : Tree} (ok : check s p q f = true) :
    Take (denote ρ p) (denote ρ q) (denote ρ f) := by
  have perm := permute ρ (partition ok).complete
  exact (flatten ρ p).mp.trans (perm.trans ((split ρ q.ids f.ids).mp.trans
    ((sep_mono_left (flatten ρ q).mpr).trans (sep_mono_right (flatten ρ f).mpr))))

/-- Reification remains a proof about the actual assertion at each
    boundary. In particular, opaque leaves cannot be silently relabelled. -/
inductive Link : Tree → Assertion → Prop where
  | unit : Link .unit iprop(emp)
  | leaf (i : Occurrence) : Link (.leaf i) (ρ i)
  | pair {l r : Tree} {P Q : Assertion} (a : Link l P) (b : Link r Q) :
      Link (.pair l r) iprop(P ∗ Q)

variable {ρ} {p q f : Tree} {P Q F R : Assertion} {s : Script}

theorem Link.exactly (h : Link ρ p P) : denote ρ p = P := by
  induction h with
  | unit | leaf => rfl
  | pair _ _ a b => simp only [denote,a,b]

theorem replay (src : Link ρ p P) (req : Link ρ q Q) (fr : Link ρ f F)
    (ok : check s p q f = true) : Take P Q F := by
  rw [← src.exactly,← req.exactly,← fr.exactly]
  exact sound ρ ok

theorem discharge (h : Take P Q F) (post : Q ∗ F ⊢ R) : P ⊢ R := h.use post

theorem close (h : Take P Q F) (empty : F ⊢ emp) : P ⊢ Q :=
  h.use ((sep_mono_right empty).trans sep_emp.mp)

end
end Theseus.Framework.Separation
