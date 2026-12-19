import Theseus.Logic.Indexed
import Theseus.Logic.Rules

/-! Automatic int arrays initialized by literal clauses. The source positions
are arbitrary. Execution covers each store and the final suffix transition,
including the case where the suffix has length zero. -/

namespace Theseus.Logic.Indexed.Automatic
open CoreLife (outgoing)

abbrev Map := Std.TreeMap Nat Value

structure Site where
  id : String
  blocks : Array (Option Block)
  scope : Scope
  rest : List Scope

namespace Site

def before (s : Site) : Memory := ⟨s.blocks, s.scope :: s.rest⟩
def addr (s : Site) : Addr := ⟨s.blocks.size, 0⟩
def install (s : Site) (b : Block) : Memory :=
  let scope := {s.scope with names := (s.id, s.addr) :: s.scope.names,
                             owned := s.blocks.size :: s.scope.owned}
  ⟨s.blocks.push (some b), scope :: s.rest⟩

def building (n i : Nat) (cells : Map) : Block :=
  {storage := .auto, phase := .constructing, ty := some .int, size := n, fill := .uninit,
   scalarPrefix := some i, cells}

def initialized : Nat → Map → List Int → Map
  | _, cells, [] => cells
  | j, cells, x :: xs => initialized (j+1) (cells.insert j (.num x)) xs

def active (n : Nat) (cells : Map) : Block :=
  {storage := .auto, ty := some .int, size := n, fill := .num 0,
   cells := cells.filter (fun i _ => i < n)}

def result (xs : List Int) := active xs.length (initialized 0 ∅ xs)
def after (s : Site) (xs : List Int) := s.install (result xs)

def literals (pos : Nat → String) : Nat → List Int → List Expr
  | _, [] => []
  | j, x :: xs => .lit ⟨.int, .prvalue, pos j⟩ x :: literals pos (j+1) xs

def statement (id loc : String) (pos : Nat → String) (xs : List Int) : Stmt :=
  .seq [.arrayDecl ⟨id, .array .int xs.length, false⟩
     (.initList ⟨.array .int xs.length, .prvalue, loc⟩ (literals pos 0 xs))]

variable {s : Site} {x : Int} {xs : List Int} {p : Program} {cells : Map}
  {j n i : Nat} {loc : String} {pos : Nat → String}

theorem literal_int (loc : String) (h : Fits x) :
    literal ⟨.int, .prvalue, loc⟩ x = .num x := by
  change convert .int x = _
  have z := arithmetic_int h
  simp [arithmetic] at z
  split at z <;> simp_all

theorem literals_length : (literals pos j xs).length = xs.length := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => simp [literals, ih]

theorem present (s : Site) (b : Block) :
    (s.install b).blocks[s.blocks.size]? = some (some b) := by
  simp [install]

theorem old (s : Site) (b : Block) (k : Nat) (c : Block)
    (h : s.before.blocks[k]? = some (some c)) :
    (s.install b).blocks[k]? = some (some c) := by
  have lt : k < s.blocks.size := (Array.getElem?_eq_some_iff.mp h).choose
  simpa [before, install, Array.getElem?_push, Nat.ne_of_lt lt] using h

theorem reserve (room : s.blocks.size < 2^31) (size : n < 2^32) :
    s.before.reserveLocalArray s.id .int n = .ok (s.install (building n 0 ∅), s.addr) := by
  have lim : ¬ (4294967296 ≤ n ∨ 2147483648 ≤ s.blocks.size) :=
    not_or_intro (Nat.not_le_of_lt size) (Nat.not_le_of_lt room)
  simp [before, Memory.reserveLocalArray, Memory.reserve, lim]
  rfl

theorem store (nz : s.blocks.size ≠ 0) (lt : j < n) :
    (s.install (building n j cells)).initItem ⟨s.blocks.size, j⟩ (.num x) =
      .ok (s.install (building n (j+1) (cells.insert j (.num x)))) := by
  rw [Memory.initItem_prefix (k := j) nz (s.present _) lt rfl, ite_eq_left rfl]
  simp [install,building,Array.setIfInBounds,Array.set_push]

theorem finish (nz : s.blocks.size ≠ 0) :
    (s.install (building n n cells)).fillScalarTail s.addr n (.num 0) =
      .ok (s.install (active n cells)) := by
  simp [Memory.fillScalarTail, Memory.storageAt, addr, nz, building,
    Bind.bind, Except.bind, Pure.pure, Except.pure, active,install,
    Array.setIfInBounds,Array.set_push]

theorem items (nz : s.blocks.size ≠ 0) (fits : ∀ z ∈ xs, Fits z) (len : j + xs.length = n)
    (info : Info) (k : Code) (vs : Stack) :
    To p (.live (scalarItems info s.addr .int j (literals pos j xs) k) vs
      (s.install (building n j cells)))
      (.live k vs (s.install (active n (initialized j cells xs)))) := by
  induction xs generalizing j cells with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst j
    refine Segment.one ?_ rfl
    change [finishTail info s.addr n (.num 0) k vs (s.install (building n n cells))] = _
    rw [finishTail, finish nz]
    rfl
  | cons x xs ih =>
    let i : Info := ⟨.int, .prvalue, pos j⟩
    let rest := scalarItems info s.addr .int (j+1) (literals pos (j+1) xs) k
    have lit : Eval p (.lit i x) (s.install (building n j cells))
        (.num x) (s.install (building n j cells)) := by
      rw [← literal_int (pos j) (fits x (by simp))]
      exact .lit
    refine (lit (.storeItem i ⟨s.blocks.size,j⟩ :: rest) vs).trans ?_
    refine To.step (u := .live rest vs (s.install (building n (j+1) (cells.insert j (.num x))))) ?_ rfl ?_
    · change [storeItem i ⟨s.blocks.size,j⟩ rest (.num x :: vs)
        (s.install (building n j cells))] = _
      have lt : j < n := by simp at len; omega
      simp [storeItem, pop, store nz lt, Bind.bind, Except.bind, checked]
      rfl
    · exact ih (fun z hz => fits z (List.mem_cons_of_mem _ hz)) (by simp at len; omega)

theorem execute (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2^31)
    (size : xs.length < 2^32) (positive : 0 < xs.length) (fits : ∀ z ∈ xs, Fits z) :
    Exec p (statement s.id loc pos xs) s.before (s.after xs) := by
  intro k vs
  let i : Info := ⟨.array .int xs.length, .prvalue, loc⟩
  let d : Param := ⟨s.id, i.ty, false⟩
  let e : Expr := .initList i (literals pos 0 xs)
  let tail := Instr.push (.loc s.addr) :: .drop :: k
  refine To.step (u := .live (.exec (.arrayDecl d e) :: k) vs s.before) rfl rfl ?_
  refine To.step (u := .live (scalarItems i s.addr .int 0 (literals pos 0 xs) tail) vs
    (s.install (building xs.length 0 ∅))) ?_ rfl ?_
  · change [declareArray p d e k vs s.before] = _
    have same : (i.ty == d.ty) = true := by
      change (xs.length == xs.length) = true
      simp
    have decl : scalarReservation s.before d =
        .ok (s.install (building xs.length 0 ∅), s.addr) := by
      simp [scalarReservation,localScalarArray,d,i,Memory.scalarElement,positive]
      exact reserve room size
    apply congrArg (fun x => [x])
    apply arrayDeclaration_iff.mp
    exact .direct (by simp [e]) (.ready rfl rfl positive same
      (.scalar (by simp [literals_length]) decl (scalarItems_iff.mpr rfl)))
  · refine (items (pos := pos) nz fits (Nat.zero_add _) i tail vs).trans ?_
    refine To.step (u := .live (.drop :: k) (.loc s.addr :: vs) (s.after xs)) rfl rfl ?_
    exact Segment.one rfl rfl

theorem before_index (lt : i < j) : (initialized j cells xs)[i]? = cells[i]? := by
  induction xs generalizing j cells with
  | nil => rfl
  | cons x xs ih =>
    rw [initialized, ih (by omega)]
    simp [Std.TreeMap.getElem?_insert, Nat.ne_of_gt lt]

theorem at_index (h : xs[i]? = some x) :
    (initialized j cells xs)[j+i]? = some (.num x) := by
  induction xs generalizing j cells i with
  | nil => simp at h
  | cons y ys ih =>
    rw [initialized]
    cases i with
    | zero =>
      simp at h
      change (initialized (j+1) (cells.insert j (.num y)) ys)[j]? = _
      rw [before_index (j := j+1) (i := j) (by omega)]
      simp [h]
    | succ i =>
      rw [show j + i.succ = j + 1 + i by omega]
      exact ih h

theorem allocation (nz : s.blocks.size ≠ 0) (xs : List Int) :
    Allocation (s.after xs) s.blocks.size (result xs) .auto .int xs.length :=
  ⟨nz,s.present _,rfl,rfl,rfl⟩

theorem slot (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
    (h : xs[i]? = some x) :
    Slot (s.after xs) ⟨s.blocks.size,i⟩ (result xs) 0 .int .live (.num x) := by
  have lt := (List.getElem?_eq_some_iff.mp h).choose
  refine ⟨nz, s.present _, lt, rfl, rfl, rfl, ?_, trivial, runtime⟩
  have value := at_index (j := 0) (cells := ∅) h
  simp only [Nat.zero_add] at value
  simp [result, active, Std.TreeMap.getD_filter', value, lt, Option.filter]

end Site
end Theseus.Logic.Indexed.Automatic
