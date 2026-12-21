import Theseus.Framework.JointLoop

/-! Inference on finite physical summaries. A fragment records selected
live reads and the complete net block updates. It is a relation between
the actual endpoint stores, not a small-step trace. Source execution and
ownership remain obligations of the checked loop laws. -/
namespace Theseus.Framework.Physical
open Logic Logic.Indexed Library JointLoop

inductive Atom
  | read (atAddr : Addr) (generation : Nat)
  | write (atAddr : Addr) (generation : Nat)
  | release (block : Nat)
  | spend (slots : Nat)
  deriving DecidableEq, Repr

def erase (m : Memory) (j : Nat) : Memory := {m with blocks := m.blocks.setIfInBounds j none}

/-- A read needs a live, initialized cell. A release needs an existing
block. A spent index is a new tombstone and cannot be reused. -/
inductive Edits : Memory → Memory → List Atom → Prop
  | read {m a b g t v} (slot : Slot m a b g t .live v) (ok : v ≠ .uninit) :
      Edits m m [.read a g]
  | write {m a b g t v w} (slot : Slot m a b g t .live v) (typed : Shape t w) :
      Edits m (put m a b w) [.write a g]
  | release {m : Memory} {j b} (found : m.blocks[j]? = some (some b)) :
      Edits m (erase m j) [.release j]
  | spend (m : Memory) (n : Nat) : Edits m (Method.padded m n) [.spend n]
  | thenDo {m mid out a b} : Edits m mid a → Edits mid out b → Edits m out (a ++ b)

def reads (xs : List Atom) := xs.filterMap fun
  | .read a g => some (a,g)
  | _ => none

def writes (xs : List Atom) := xs.filterMap fun
  | .write a g => some (a,g)
  | _ => none

def released (xs : List Atom) := xs.filterMap fun
  | .release j => some j
  | _ => none

def spent (xs : List Atom) := (xs.map fun
  | .spend n => n
  | _ => 0).sum

def affected (xs : List Atom) := (writes xs).map (fun w => w.1.block) ++ released xs

/-- Whole-block facts and pointwise cells have different alias tests.
A write at another index in the same block can preserve a slot. A
retirement invalidates every generation and every index of the block. -/
inductive Projection
  | block (j : Nat)
  | cell (a : Addr)
  deriving DecidableEq, Repr

def Projection.blocked (p : Projection) (xs : List Atom) : Bool :=
  match p with
  | .block j => (affected xs).contains j
  | .cell a => (writes xs).any (fun w => decide (a = w.1)) || (released xs).contains a.block

def Projection.Kept (p : Projection) (m out : Memory) : Prop :=
  match p with
  | .block j => j < m.blocks.size → out.blocks[j]? = m.blocks[j]?
  | .cell a => ∀ {b g t ph v}, Slot m a b g t ph v → ∃ c, Slot out a c g t ph v

def keep (xs : List Atom) (projections : List Projection) :=
  projections.filter (fun p => !(p.blocked xs))

def rebuild (xs : List Atom) (projections : List Projection) :=
  projections.filter (fun p => p.blocked xs)

def shell (extent width : Nat) := (List.range' extent width).map Projection.block

structure Frame (m out : Memory) (xs : List Atom) : Prop where
  size : out.blocks.size = m.blocks.size + spent xs
  scopes : out.scopes = m.scopes
  prior : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  fresh : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  gone : ∀ j ∈ released xs, out.blocks[j]? = some none
  protect : ∀ p : Projection, p.blocked xs = false → p.Kept m out

variable {m mid out : Memory} {xs ys : List Atom}

theorem Projection.append (p : Projection) :
    p.blocked (xs ++ ys) = (p.blocked xs || p.blocked ys) := by
  cases p <;> simp only [blocked,affected,writes,released,List.filterMap_append,
    List.map_append,List.contains_append,List.any_append,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]

theorem Frame.thenDo (one : Frame m mid xs) (two : Frame mid out ys) :
    Frame m out (xs ++ ys) := by
  have prior := one.size
  refine ⟨by simp [two.size,one.size,spent,Nat.add_assoc],two.scopes.trans one.scopes,
    fun j h => two.prior j (one.prior j h),?_,?_,?_⟩
  · intro j lo hi
    rcases Nat.lt_or_ge j mid.blocks.size with old|new
    · exact two.prior _ (one.fresh _ lo old)
    · exact two.fresh _ new hi
  · intro j h
    rw [released,List.filterMap_append] at h
    rcases List.mem_append.mp h with old|new
    · exact two.prior _ (one.gone _ old)
    · exact two.gone _ new
  · intro p h
    rw [Projection.append,Bool.or_eq_false_iff] at h
    have first := one.protect _ h.1
    have next := two.protect _ h.2
    cases p with
    | block j =>
      intro small
      exact (next (by omega)).trans (first small)
    | cell a =>
      intro b g t ph v slot
      obtain ⟨_,stored⟩ := first slot
      exact next stored

theorem Edits.frame (proof : Edits m out xs) : Frame m out xs := by
  induction proof with
  | read =>
    refine ⟨rfl,rfl,fun _ e => e,fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi),?_,?_⟩
    · intro j h; cases h
    · intro p _
      cases p with
      | block => exact fun _ => rfl
      | cell => exact fun slot => ⟨_,slot⟩
  | @write u a b g t v w slot _ =>
    have ch := Changes.write (W := (· = a.block)) slot w rfl
    refine ⟨ch.size,ch.scopes,ch.dead,ch.retired,?_,?_⟩
    · intro j h; cases h
    · intro p h
      cases p with
      | block j =>
        intro lt
        apply ch.same j lt
        rintro rfl
        simp [Projection.blocked,affected,writes,released] at h
      | cell d =>
        intro c g' t' ph z old
        apply slot.frame old _ w
        rintro rfl
        simp [Projection.blocked,writes,released] at h
  | @release u i b present =>
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    have size : (erase u i).blocks.size = u.blocks.size := by simp [erase]
    have same (j) (ne : i ≠ j) : (erase u i).blocks[j]? = u.blocks[j]? := by simp [erase,ne]
    refine ⟨size,rfl,?_,by omega,?_,?_⟩
    · intro j old
      by_cases eq : i = j
      · subst j; rw [present] at old; cases old
      · exact (same j eq).trans old
    · intro j h
      obtain rfl := List.mem_singleton.mp h
      simp [erase,lt]
    · intro p h
      cases p with
      | block j =>
        intro _
        apply same
        rintro rfl
        simp [Projection.blocked,affected,writes,released] at h
      | cell d =>
        intro b' g t ph z old
        refine ⟨_,old.transport (same d.block ?_) old.runtime⟩
        rintro rfl
        simp [Projection.blocked,writes,released] at h
  | spend u n =>
    have ch := Changes.holes u n (fun _ => False)
    refine ⟨ch.size,ch.scopes,ch.dead,ch.retired,?_,?_⟩
    · intro j h; cases h
    · intro p _
      cases p with
      | block j => exact fun lt => ch.same j lt id
      | cell d =>
        intro b g t ph v old
        exact ⟨_,old.transport (Object.holes_at
          (Array.getElem?_eq_some_iff.mp old.present).choose n) old.runtime⟩
  | thenDo _ _ ih₁ ih₂ => exact ih₁.thenDo ih₂

/-- A projection cannot justify a read with a generation that was not
present initially. New spent storage contains only retired temporaries. -/
theorem Edits.origin (proof : Edits m out xs) {j : Nat} {b : Block}
    (present : out.blocks[j]? = some (some b)) :
    ∃ c, m.blocks[j]? = some (some c) ∧ c.generation = b.generation := by
  induction proof generalizing b with
  | read => exact ⟨_,present,rfl⟩
  | @write u a c g t v w slot _ =>
    by_cases eq : a.block = j
    · subst j
      have after := (slot.after (w := w) (by assumption)).present
      cases Option.some.inj (Option.some.inj (after.symm.trans present))
      exact ⟨_,slot.present,rfl⟩
    · exact ⟨b,by simpa [put,eq] using present,rfl⟩
  | @release u i c prior =>
    by_cases eq : i = j
    · subst j
      have lt := (Array.getElem?_eq_some_iff.mp prior).choose
      simp [erase,lt] at present
    · exact ⟨b,by simpa [erase,eq] using present,rfl⟩
  | spend u n =>
    have ch := Changes.holes u n (fun _ => False)
    rcases Nat.lt_or_ge j u.blocks.size with old|new
    · exact ⟨b,(ch.same _ old id).symm.trans present,rfl⟩
    · have bad := (ch.retired _ new (Array.getElem?_eq_some_iff.mp present).choose).symm.trans present
      cases bad
  | thenDo _ _ ih₁ ih₂ =>
    obtain ⟨_,seen,same⟩ := ih₂ present
    obtain ⟨_,before,eq⟩ := ih₁ seen
    exact ⟨_,before,eq.trans same⟩

theorem Edits.support (proof : Edits m out xs) {a : Addr} {g : Nat}
    (use : (a,g) ∈ reads xs ∨ (a,g) ∈ writes xs) :
    ∃ c, m.blocks[a.block]? = some (some c) ∧ c.generation = g := by
  induction proof with
  | read slot _ | write slot _ =>
    simp [reads,writes] at use
    obtain ⟨rfl,rfl⟩ := use
    exact ⟨_,slot.present,slot.gen⟩
  | release | spend => simp [reads,writes] at use
  | @thenDo _ _ _ left right first _ ih₁ ih₂ =>
    have parts : ((a,g) ∈ reads left ∨ (a,g) ∈ writes left) ∨
        ((a,g) ∈ reads right ∨ (a,g) ∈ writes right) := by
      simp only [reads,writes,List.filterMap_append,List.mem_append] at use ⊢
      rcases use with (l|r)|(l|r)
      · exact .inl (.inl l)
      · exact .inr (.inl r)
      · exact .inl (.inr l)
      · exact .inr (.inr r)
    rcases parts with left|right
    · exact ih₁ left
    · obtain ⟨_,seen,same⟩ := ih₂ right
      obtain ⟨_,before,eq⟩ := first.origin seen
      exact ⟨_,before,eq.trans same⟩

theorem Frame.kept (proof : Frame m out xs) {ps : List Projection} {p : Projection}
    (selected : p ∈ keep xs ps) : p.Kept m out :=
  proof.protect _ (by simpa using (List.mem_filter.mp selected).2)

/-- The key fixes the successor through the table's update function.
Rows are proposals on the pre-state. Comparing the whole row rejects
overlapping cases with different charges, effects or successor keys. -/
structure Row where
  guard : List Atom
  advance : Option (List Atom × Nat)
  deriving DecidableEq, Repr

def select : List Row → Option Row
  | [] => none
  | r::rs => if rs.all (fun s => decide (s = r)) then some r else none

theorem agrees {rs : List Row} {r : Row} (ok : select rs = some r) :
    r ∈ rs ∧ ∀ s ∈ rs, s = r := by
  cases rs with
  | nil => cases ok
  | cons first rest =>
    simp only [select] at ok
    split at ok
    · rename_i same
      cases ok
      refine ⟨List.mem_cons_self,?_⟩
      intro s mem
      rcases List.mem_cons.mp mem with eq|tail
      · exact eq
      · exact of_decide_eq_true (List.all_eq_true.mp same _ tail)
    · cases ok

structure Table (σ α : Type) where
  rows : σ → List α → List Row
  update : σ → α → List α → Nat → σ

namespace Table
variable {σ α β : Type} (T : Table σ α) (D : Model σ α β)

/-- Empty input may only select a terminal guard. -/
def turn (q : σ) (ys : List α) : Option (Decision σ) := do
  let r ← select (T.rows q ys)
  match r.advance,ys with
  | none,_ => some (.stop (spent r.guard))
  | some _,[] => none
  | some (body,key),x::tail => some (.advance (spent r.guard) (spent body) (T.update q x tail key))

def cost : σ → List α → Option Nat
  | q,[] => match T.turn q [] with
    | some (.stop g) => some g
    | _ => none
  | q,x::tail => match T.turn q (x::tail) with
    | some (.stop g) => some g
    | some (.advance g b next) => (cost next tail).map (g+b+·)
    | none => none

/-- A position-independent local check. No induction hypothesis on the
suffix and no cost of a complete traversal are registration inputs. -/
def Matches := ∀ q ys, T.turn q ys = some (D.turn ⟨q,ys,0⟩)

variable {T D}
theorem Matches.cost (ok : T.Matches D) (q : σ) (ys : List α) :
    T.cost q ys = some (D.cost q ys) := by
  induction ys generalizing q with
  | nil => rw [Table.cost,ok]; rfl
  | cons x ys ih =>
    rw [Table.cost,ok,Model.cost]
    simp only [Model.turn]
    cases D.decide q x ys <;> simp only [ih,Option.map_some]

theorem Matches.stop (ok : T.Matches D) {p : Program} {site : Site p} {γ : Iris.GName}
    (law : D.Laws γ site) {z : Cursor σ α} {u v : Memory} (seen : D.plan.Seen z u false v) :
    D.Stop γ site z u v ∧ T.cost z.state z.rest = some (v.blocks.size - u.blocks.size) := by
  have stop := law.stop seen
  refine ⟨stop,?_⟩
  rw [ok.cost,stop.paid,Nat.add_sub_cancel_left]
  rfl

theorem Matches.balance (ok : T.Matches D) {p : Program} {site : Site p} {γ : Iris.GName}
    (law : D.Laws γ site) {z t : Cursor σ α} {u v w : Memory}
    (edge : D.plan.Advanced z u v t w) :
    D.Joint γ site z u v t w ∧
    (T.cost t.state t.rest).map (w.blocks.size + ·) =
      (T.cost z.state z.rest).map (u.blocks.size + ·) := by
  have both := law.advance edge
  refine ⟨both,?_⟩
  rw [ok.cost,ok.cost,Option.map_some,Option.map_some]
  exact congrArg some both.charge.balance

def guard (T : Table σ α) (z : Cursor σ α) :=
  ((select (T.rows z.state z.rest)).map Row.guard).getD []

def body (T : Table σ α) (z : Cursor σ α) :=
  (((select (T.rows z.state z.rest)).bind Row.advance).map Prod.fst).getD []

end Table

variable {σ α β : Type} {p : Program} {site : Site p} {γ : Iris.GName}
  {T : Table σ α} {D : Model σ α β} {z t : Cursor σ α} {u v w : Memory}

/-- A rejected row has no checked certificate. The rows must describe
the activation itself, including the guard's paid temporary slots. -/
structure Checked (T : Table σ α) (D : Model σ α β) (γ : Iris.GName) (site : Site p) : Prop where
  laws : D.Laws γ site
  matchesPlan : T.Matches D
  guard : ∀ z, D.Live z → Edits (D.store z) (D.tested z) (T.guard z)
  body : ∀ z t, D.Live z → D.Move z t → Edits (D.tested z) (D.store t) (T.body z)

theorem Checked.seen (check : Checked T D γ site) {flag : Bool}
    (h : D.plan.Seen z u flag v) :
    Frame u v (T.guard z) ∧ (D.turn z).flag = flag := by
  have start : u = D.store z := h.holds.2
  have after : v = D.tested z := h.checked.2
  subst u v
  exact ⟨(check.guard _ h.toLive).frame,h.checked.1⟩

theorem Checked.stop (check : Checked T D γ site) (h : D.plan.Seen z u false v) :
    Frame u v (T.guard z) ∧ D.Stop γ site z u v ∧
      T.cost z.state z.rest = some (v.blocks.size - u.blocks.size) :=
  ⟨(check.seen h).1,check.matchesPlan.stop check.laws h⟩

theorem Checked.advance (check : Checked T D γ site) (h : D.plan.Advanced z u v t w) :
    Frame u w (T.guard z ++ T.body z) ∧ D.Joint γ site z u v t w ∧
      (T.cost t.state t.rest).map (w.blocks.size + ·) =
        (T.cost z.state z.rest).map (u.blocks.size + ·) := by
  refine ⟨(check.seen h.toSeen).1.thenDo ?_,check.matchesPlan.balance check.laws h⟩
  have start : u = D.store z := h.holds.2
  have guard : v = D.tested z := h.checked.2
  have after : w = D.store t := h.change.2
  subst u v w
  exact (check.body _ _ h.toSeen.toLive h.change.1).frame

end Theseus.Framework.Physical
