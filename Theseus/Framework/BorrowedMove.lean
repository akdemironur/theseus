import Theseus.Framework.BorrowedState

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

/-- A proof of disjointness covers private blocks and the entire backing
    allocation. A method's write set is always checked against the frame. -/
def Apart (width : Nat) (a b : Asset α) :=
  ∀ i, a.contains width i → ¬ b.contains width i

inductive Separate (width : Nat) (head : Asset α) : List (Asset α) → Prop where
  | nil : Separate width head []
  | cons {u us} : Apart width head u → Separate width head us → Separate width head (u::us)

theorem Separate.use (sep : Separate F.width a ds) (mem : b ∈ ds) : Apart F.width a b := by
  induction sep with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · exact h
    exact ih tail

theorem Context.after (h : Context F m s n ds) (change : Changes m out cost W)
    (now : ∀ u ∈ rest, Supports F out u)
    (keep : ∀ u ∈ ds, ∀ j, u.contains F.width j → ∃ v ∈ rest, v.contains F.width j) :
    Context F out s (n+cost) rest := by
  refine ⟨change.scopes.trans h.scopes,change.runtime h.runtime,by rw [change.size,h.size],
    by have := h.positive; omega,now,?_⟩
  intro j b hb
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  by_cases old : j < m.blocks.size
  · have seen : m.blocks[j]? = some m.blocks[j] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[j] with
    | none => rw [eq] at seen; rw [change.dead _ seen] at hb; cases hb
    | some c =>
      rw [eq] at seen
      obtain ⟨u,mem,slot⟩ := h.cover j c seen
      exact keep u mem j slot
  rw [change.retired _ (Nat.le_of_not_gt old) lt] at hb
  cases hb

theorem Context.call (h : Context F m s n (.object r x::ds))
    (change : Changes m out cost W) (live : F.live r out) (writes : ∀ i, W i → r.owns F.width i)
    (sep : Separate F.width (.object r x) ds) :
    Context F out s (n+cost) (.object r y::ds) := by
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine h.after change ?_ ?_
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨live,base.after change⟩
    have known := h.valid u (.tail _ tail)
    exact known.transport (change.runtime h.runtime) (fun i hi =>
      change.same i (known.bound hi) (fun w => sep.use tail i (writes i w) hi))
  · intro u mem i hi
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,hi⟩
    exact ⟨u,.tail _ tail,hi⟩

theorem Context.output (h : Context F m s n (.object r x::.data j [z]::ds))
    (change : Changes m out cost W) (live : F.live r out)
    (writes : ∀ i, W i → r.owns F.width i ∨ i = j)
    (sep : Separate F.width (.object r x) ds) (apart : Separate F.width (.data j [z]) ds) :
    Context F out s (n+cost) (.object r y::.data j [answer]::ds) := by
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine h.after change ?_ ?_
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨live,base.after change⟩
    rcases List.mem_cons.mp tail with rfl | tail
    · exact Plain.after (h.valid _ (.tail _ (.head _))) change
    have known := h.valid u (.tail _ (.tail _ tail))
    refine known.transport (change.runtime h.runtime) (fun i hi =>
      change.same i (known.bound hi) (fun w => ?_))
    rcases writes i w with inside | eq
    · exact sep.use tail i inside hi
    exact apart.use tail i eq hi
  · intro u mem i hi
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,hi⟩
    rcases List.mem_cons.mp tail with rfl | tail
    · exact ⟨_,.tail _ (.head _),hi⟩
    exact ⟨u,.tail _ (.tail _ tail),hi⟩

theorem Context.dead (h : Context F m s n (.object r x::ds))
    (gone : Gone F m out r) (size : xs.length = r.size) (older : r.base < r.root)
    (sep : Separate F.width (.object r x) ds) :
    Context F out s n (.data r.base xs::ds) := by
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,gone.scopes] using h.runtime
  obtain ⟨_,base⟩ := h.valid _ (.head _)
  refine ⟨gone.scopes.trans h.scopes,rt,gone.size.trans h.size,h.positive,?_,?_⟩
  · intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · change Plain out r.base xs.length
      rw [size]
      exact base.transport (gone.prior _ (fun hi => Nat.not_le_of_lt older hi.1))
    exact (h.valid _ (.tail _ tail)).transport rt (fun i hi =>
      gone.prior i (fun inside => sep.use tail i (Or.inl inside) hi))
  · intro j b hb
    have away : ¬ r.inside F.width j := by
      intro inObj
      rw [gone.retired _ inObj] at hb
      cases hb
    obtain ⟨u,mem,slot⟩ := h.cover _ _ ((gone.prior _ away).symm.trans hb)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨_,.head _,Or.resolve_left slot away⟩
    exact ⟨u,.tail _ tail,slot⟩

abbrev clear := Library.Dynamic.released

theorem Context.remove (h : Context F m s n (.data j xs::ds))
    (sep : Separate F.width (.data j xs) ds) :
    Context F (clear m j) s n ds := by
  obtain ⟨_,_,hb,_⟩ := (show Plain m j xs.length from h.valid _ (.head _))
  refine ⟨h.scopes,h.runtime,by simp [clear,Library.Dynamic.released,h.size],h.positive,?_,?_⟩
  · intro u mem
    exact (h.valid _ (.tail _ mem)).transport h.runtime (fun i hi =>
      Library.Dynamic.released_other m (fun eq => sep.use mem i eq hi))
  · intro i b hi
    have diff : i ≠ j := by
      rintro rfl
      rw [show (clear m i).blocks[i]? = some none from Library.Dynamic.released_at hb] at hi
      cases hi
    obtain ⟨u,mem,slot⟩ := h.cover _ _ ((Library.Dynamic.released_other m diff).symm.trans hi)
    rcases List.mem_cons.mp mem with rfl | tail
    · exact (diff slot).elim
    exact ⟨u,tail,slot⟩

end Theseus.Framework.Borrowed
