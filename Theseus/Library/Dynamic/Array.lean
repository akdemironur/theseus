import Theseus.Library.Dynamic.New
import Theseus.Library.Reverse.ClientArray

/-! Initialized int arrays. The bound may exceed the explicit prefix.
The machine reserves a dynamic block, keeps it on the lexical rollback
list while initializing, then publishes exactly that block. -/

namespace Theseus.Library.Dynamic
open Logic Logic.Indexed
open Logic.Indexed.Automatic.Site (initialized literals at_index literal_int)

inductive Clauses (p : Program) : List Expr → List Int → Prop where
  | nil : Clauses p [] []
  | cons : (∀ m, Eval p e m (.num x) m) → Clauses p es xs →
      Clauses p (e :: es) (x :: xs)

variable {m : Memory} {i ai : Info} {e : Expr} {es : List Expr} {xs : List Int}
    {n j t : Nat} {x : Int} {p : Program}

theorem Clauses.length (h : Clauses p es xs) : es.length = xs.length := by
  induction h <;> simp [*]

theorem Clauses.literals (pos : Nat → String) (j : Nat) (fits : ∀ z ∈ xs, Fits z) :
    Clauses p (literals pos j xs) xs := by
  induction xs generalizing j with
  | nil => exact .nil
  | cons x xs ih =>
    refine .cons (fun m => ?_) (ih (j+1) (fun z hz => fits z (List.mem_cons_of_mem _ hz)))
    rw [← literal_int (pos j) (fits x (by simp))]
    exact Eval.lit

def values (n : Nat) (xs : List Int) : List Int := xs ++ List.replicate (n - xs.length) 0

theorem values_length (space : xs.length ≤ n) : (values n xs).length = n := by
  simp [values]; omega

def building (n j : Nat) (cells : Automatic.Map) : Block :=
  {uninit true n with phase := .constructing, scalarPrefix := some j, cells}

def complete (n j : Nat) (cells : Automatic.Map) : Block :=
  {uninit true n with fill := .num 0, cells := cells.filter (fun i _ => i < j)}

def array (n : Nat) (xs : List Int) := complete n xs.length (initialized 0 ∅ xs)

/-- Temporary ownership for rollback. Successful publication restores
the previous list and retains only the lifetime of the allocation. -/
def staged (m : Memory) (b : Block) : Memory :=
  {install m b with scopes := match m.scopes with
    | [] => []
    | s :: rest => {s with owned := m.blocks.size :: s.owned} :: rest}

theorem array_allocated (space : xs.length ≤ n) (nz : m.blocks.size ≠ 0)
    (rt : m.constantFloor = none) :
    Allocated m (install m (array n xs)) true n (some (values n xs)) := by
  refine ⟨rfl,rt,_,rfl,⟨nz,installed _ _,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    values_length space,?_⟩
  intro j x h
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  rw [values_length space] at lt
  refine ⟨nz,installed _ _,lt,rfl,rfl,rfl,?_,trivial,rt⟩
  unfold values at h
  by_cases inPrefix : j < xs.length
  · rw [List.getElem?_append_left inPrefix] at h
    have v := at_index (j := 0) (cells := ∅) h
    simp only [Nat.zero_add] at v
    simp [array,complete,Std.TreeMap.getD_filter',v,inPrefix,Option.filter]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt inPrefix),
        List.getElem?_replicate_of_lt (by omega)] at h
    cases Option.some.inj h
    simp [array,complete,Std.TreeMap.getD_filter',inPrefix,Option.filter]
    split <;> rfl

variable {cells : Automatic.Map}

theorem reserve (scope : Scoped m) (room : m.blocks.size < 2^31) (size : n < 2^32) :
    m.reserveScalarArray .int n = .ok (staged m (building n 0 ∅),addr m) := by
  have limit : ¬ (4294967296 ≤ n ∨ 2147483648 ≤ m.blocks.size) :=
    not_or_intro (Nat.not_le.mpr size) (Nat.not_le.mpr room)
  obtain ⟨s,rest,sc,_⟩ := scope
  simp [Memory.reserveScalarArray,Memory.reserve,Memory.scalarElement,limit,sc,
    Bind.bind,Except.bind,Pure.pure,Except.pure,staged]
  exact ⟨rfl,rfl⟩

theorem store (nz : m.blocks.size ≠ 0) (lt : j < n) :
    (staged m (building n j cells)).initItem ⟨m.blocks.size,j⟩ (.num x) =
      .ok (staged m (building n (j+1) (cells.insert j (.num x)))) := by
  have pres : (staged m (building n j cells)).blocks[m.blocks.size]? =
      some (some (building n j cells)) := installed m _
  rw [Memory.initItem_prefix (k := j) nz pres lt rfl,ite_eq_left rfl]
  simp [staged,install,building,Array.setIfInBounds,Array.set_push]

theorem finish (nz : m.blocks.size ≠ 0) (le : j ≤ n) :
    (staged m (building n j cells)).fillScalarTail (addr m) j (.num 0) =
      .ok (staged m (complete n j cells)) := by
  simp [Memory.fillScalarTail,Memory.storageAt,addr,nz,building,complete,uninit,le,staged,install,
    Memory.scalarElement,Bind.bind,Except.bind,Pure.pure,Except.pure,Array.setIfInBounds,Array.set_push]

theorem publish (scope : Scoped m) (nz : m.blocks.size ≠ 0) :
    (staged m (complete n j cells)).releaseScalarArray (addr m) =
      .ok (install m (complete n j cells)) := by
  obtain ⟨s,rest,sc,absent⟩ := scope
  have filter : s.owned.filter (· != m.blocks.size) = s.owned := by
    apply List.filter_eq_self.mpr
    intro a mem
    exact bne_iff_ne.mpr (fun eq => absent (eq ▸ mem))
  simp [Memory.releaseScalarArray,Memory.storageAt,addr,nz,complete,uninit,staged,install,
    Memory.scalarElement,sc,filter,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

/-- Run a known prefix and stop before evaluating any following
clause. In particular, there is no premature zero fill or publication. -/
theorem Clauses.prefix_items (clauses : Clauses p es xs) (nz : m.blocks.size ≠ 0)
    (space : j + xs.length ≤ n) (i : Info) (tail : List Expr) (k : Code) (vs : Stack) :
    To p (.live (scalarItems i (addr m) .int j (es ++ tail) k) vs (staged m (building n j cells)))
      (.live (scalarItems i (addr m) .int (j + xs.length) tail k) vs
        (staged m (building n (j + xs.length) (initialized j cells xs)))) := by
  induction clauses generalizing j cells with
  | nil => exact .refl
  | @cons e x es xs ev _ ih =>
    let rest := scalarItems i (addr m) .int (j+1) (es ++ tail) k
    refine (ev _ (.storeItem e.info ⟨m.blocks.size,j⟩ :: rest) vs).trans ?_
    refine To.step (u := .live rest vs
      (staged m (building n (j+1) (cells.insert j (.num x))))) ?_ rfl ?_
    · change [storeItem e.info ⟨m.blocks.size,j⟩ rest (.num x :: vs)
        (staged m (building n j cells))] = _
      have lt : j < n := by simp at space; omega
      simp [storeItem,pop,store nz lt,Bind.bind,Except.bind,checked]
      rfl
    · rw [show j + (x :: xs).length = j + 1 + xs.length by simp; omega]
      exact ih (by simp at space; omega)

theorem Clauses.items (clauses : Clauses p es xs) (nz : m.blocks.size ≠ 0)
    (space : j + xs.length ≤ n) (i : Info) (k : Code) (vs : Stack) :
    To p (.live (scalarItems i (addr m) .int j es k) vs (staged m (building n j cells)))
      (.live k vs (staged m (complete n (j + xs.length) (initialized j cells xs)))) := by
  have run := clauses.prefix_items (cells := cells) nz space i [] k vs
  rw [List.append_nil] at run
  refine run.trans (Segment.one ?_ rfl)
  change [finishTail i (addr m) (j + xs.length) (.num 0) k vs
    (staged m (building n (j + xs.length) (initialized j cells xs)))] = _
  rw [finishTail,finish nz space]

theorem begin_array (type : i.ty = .ptr .int) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array .int t) (space : es.length ≤ n) (scope : Scoped m)
    (room : m.blocks.size < 2^31) (size : n < 2^32) (k : Code) (vs : Stack) :
    To p (.live (.eval (.newObj i (some e) (some (.initList ai es))) :: k) vs m)
      (.live (scalarItems i (addr m) .int 0 es (.publishArray i (addr m) :: k)) vs
        (staged m (building n 0 ∅))) := by
  let init := some (Expr.initList ai es)
  let tail := Instr.publishArray i (addr m) :: k
  refine To.step (u := .live (.eval e :: .allocateArray i init :: k) vs m) rfl rfl ?_
  refine (bound _ _).trans ?_
  refine To.step (u := .live (scalarItems i (addr m) .int 0 es tail) vs
    (staged m (building n 0 ∅))) ?_ rfl ?_
  · change [enterUnwind (allocateArray i k m (arrayRequest i init) (.num n :: vs))] = _
    have req : arrayRequest i init = .ok (.scalars .int es) := by
      simp only [init,arrayRequest,type,Expr.info,elem]
      rfl
    have le : ¬ (n : Int) < (ArrayRequest.scalars .int es).count := by
      simp only [ArrayRequest.count]
      omega
    rw [req,allocateArray,ite_eq_right le,Int.toNat_natCast,beginAllocation,reserve scope room size]
    cases es <;> rfl
  exact .refl

theorem new_array (type : i.ty = .ptr .int) (bound : Eval p e m (.num n) m)
    (elem : ai.ty = .array .int t) (clauses : Clauses p es xs) (space : xs.length ≤ n)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (size : n < 2^32) :
    Eval p (.newObj i (some e) (some (.initList ai es))) m
      (.ptr (addr m)) (install m (array n xs)) := by
  intro k vs
  let tail := Instr.publishArray i (addr m) :: k
  refine (begin_array type bound elem (es := es) (by rw [clauses.length]; exact space)
    scope room size k vs).trans ?_
  refine (clauses.items nz (by simpa using space : 0 + xs.length ≤ n) i tail vs).trans ?_
  rw [Nat.zero_add]
  refine Segment.one ?_ rfl
  change [publishArray i (addr m) k vs (staged m (array n xs))] = _
  rw [publishArray,array,publish scope nz]

end Theseus.Library.Dynamic
