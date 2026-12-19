import Theseus.Library.Dynamic.Rules
import Theseus.Logic.GuardLocal
import Theseus.Logic.ManyRules
import Theseus.Logic.ReturnRules

/-! A throwing clause interrupts scalar array initialization at an
arbitrary position. In a fresh lexical scope the unwind retires the
pending array, preserves the caller and keeps the exception alive. -/
noncomputable section
namespace Theseus.Library.Dynamic.Rollback
open Logic Logic.Indexed Iris Iris.BI
open Logic.Indexed.Automatic.Site (initialized)
local bi (IProp CppGF)

def errorBlock (z : Int) : Block :=
  {storage := .exception, ty := some .int, size := 1, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num z)}

def raised (m : Memory) : ExceptionObject := ⟨.int,.loc ⟨m.blocks.size+1,0⟩⟩

def restored (m : Memory) (z : Int) : Memory :=
  {m with blocks := (m.blocks.push none).push (some (errorBlock z))}

/-- A throwing integer initializer may depend on its incoming store.
Before propagation it appends only the exception object. -/
def Raises (p : Program) (f : Expr) (m : Memory) (z : Int) : Prop :=
  ∀ k vs, escapesCleanup ⟨.int,.loc (addr m)⟩ k = false →
    To p (.live (.eval f :: k) vs m)
      (.live (.propagate ⟨.int,.loc (addr m)⟩ :: k) vs (install m (errorBlock z)))

def attempt (del i ai : Info) (e : Expr) (es : List Expr) :=
  Stmt.block [.eval (.deleteObj del true (.newObj i (some e) (some (.initList ai es))))]

def before (m : Memory) (n : Nat) (xs : List Int) :=
  staged m.enter (building n xs.length (initialized 0 ∅ xs))

variable {m : Memory} {p : Program} {i ai del : Info} {e f : Expr}
  {es rest : List Expr} {n t : Nat} {xs : List Int} {z : Int}
  {k : Code} {vs : Stack} {γ : GName}

theorem conditional {test arg other : Expr} {cond thr : Info}
    (yes : Eval p test m (.num 1) m) (value : Eval p arg m (.num z) m)
    (ty : arg.info.ty = .int) (rt : m.constantFloor = none) (room : m.blocks.size < 2^31) :
    Raises p (.cond cond test (.raise thr (some arg)) other) m z := by
  have alloc : m.newException .int (.num z) = .ok (install m (errorBlock z),.loc (addr m)) := by
    simp [Memory.newException,Memory.reserve,Nat.not_le.mpr room,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,rfl⟩
  intro k vs safe
  let good := [Instr.eval (.raise thr (some arg))]
  let bad := [Instr.eval other]
  refine To.step (u := .live (.eval test :: .choose cond good bad :: k) vs m) rfl rfl ?_
  refine (yes _ _).trans ?_
  refine (To.choose (b := true) (by rfl)).trans ?_
  exact To.raiseInt value ty (by simp [Memory.inConstant,rt]) alloc safe

private theorem skip (ex : ExceptionObject) (i : Info) (a : Addr) (j : Nat)
    (es : List Expr) (k : Code) :
    nextUnwind ex (scalarItems i a .int j es k) = nextUnwind ex k ∧
    escapesCleanup ex (scalarItems i a .int j es k) = escapesCleanup ex k := by
  induction es generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih => exact ih (j+1)

theorem cleanup :
    (install (before m n xs) (errorBlock z)).leave = restored m z := by
  let b := building n xs.length (initialized 0 ∅ xs)
  let tmp := install (install m b) (errorBlock z)
  have h : tmp.blocks[m.blocks.size]? = some (some b) := by
    simp [tmp,install,Array.getElem?_push]
  change (match tmp.blocks[m.blocks.size]? with
    | some (some {storage := .member, ..}) => tmp
    | _ => tmp.expire m.blocks.size) = _
  rw [h]
  change tmp.expire m.blocks.size = _
  have size : tmp.blocks.size = (m.blocks.size+1)+1 := by simp [tmp,install]
  unfold Memory.expire
  rw [size,Memory.retire,h]
  simp [tmp,install,b,building,uninit,restored,Array.setIfInBounds,Array.set_push]
  omega

theorem reclaimed (m : Memory) (z : Int) :
    (restored m z).blocks[m.blocks.size]? = some none := by
  simp [restored,Array.getElem?_push]

theorem exception_live (m : Memory) (z : Int) :
    (restored m z).load (raised m).loc = .ok (.num z) := by
  have present : (restored m z).blocks[m.blocks.size+1]? = some (some (errorBlock z)) := by
    simpa only [Array.size_push,install,restored] using installed {m with blocks := m.blocks.push none} (errorBlock z)
  simp [Memory.load,raised,Memory.element,Memory.storageAt,present,Memory.accessFault,
    Memory.cellPhase,errorBlock]

theorem unwind (type : i.ty = .ptr .int)
    (bound : Eval p e m.enter (.num n) m.enter)
    (elem : ai.ty = .array .int t) (clauses : Clauses p es xs)
    (space : (es ++ f :: rest).length ≤ n)
    (fail : Raises p f (before m n xs) z) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (size : n < 2^32)
    (safe : escapesCleanup (raised m) k = false) :
    To p (.live (.exec (attempt del i ai e (es ++ f :: rest)) :: k) vs m)
      (.live (.propagate (raised m) :: k) vs (restored m z)) := by
  let ret := Instr.free del true :: .drop :: .leave :: k
  let tail := Instr.publishArray i (addr m.enter) :: ret
  let cont := scalarItems i (addr m.enter) .int (xs.length+1) rest tail
  let pending := Instr.storeItem f.info ⟨m.blocks.size,xs.length⟩ :: cont
  have scope : Scoped m.enter := ⟨{},m.scopes,rfl,by simp⟩
  have le : 0 + xs.length ≤ n := by simp [clauses.length] at space; omega
  refine Arguments.block.trans ?_
  refine To.step (u := .live (.eval (.deleteObj del true
    (.newObj i (some e) (some (.initList ai (es ++ f :: rest))))) :: .drop :: .leave :: k)
    vs m.enter) rfl rfl ?_
  refine To.step rfl rfl ((begin_array type bound elem space scope room size ret vs).trans ?_)
  have pre := clauses.prefix_items (m := m.enter) (cells := ∅) nz le i (f :: rest) tail vs
  rw [Nat.zero_add] at pre
  refine pre.trans ?_
  have skipRest := skip (raised m) i (addr m.enter) (xs.length+1) rest tail
  have allowed : escapesCleanup (raised m) pending = false := skipRest.2.trans safe
  have next : nextUnwind (raised m) pending = .cleanup [.leave] k := skipRest.1
  have empty : (install (before m n xs) (errorBlock z)).actions = [] := by
    simp [Memory.actions,Memory.interleaveExits,install,before,staged,Memory.enter]
  have id : (⟨.int,.loc (addr (before m n xs))⟩ : ExceptionObject) = raised m := by
    simp [raised,addr,before,staged,install,Memory.enter]
  have start := fail pending vs
  rw [id] at start
  have path := (start allowed).trans (Arguments.propagate next empty)
  rw [cleanup] at path
  exact path

theorem preserve (m : Memory) (z : Int) (j : Nat) (lt : j < m.blocks.size) :
    (restored m z).blocks[j]? = m.blocks[j]? := by
  simp [restored,Array.getElem?_push,Nat.ne_of_lt lt,Nat.ne_of_lt (Nat.lt_succ_of_lt lt)]

def raisedPost (m : Memory) (z : Int) : Ensures := fun exit out events => iprop(
  ⌜exit = .raised (raised m) ∧ events = [] ∧ out = restored m z ∧
   out.blocks[m.blocks.size]? = some none ∧ out.load (raised m).loc = .ok (.num z)⌝)

theorem rule (type : i.ty = .ptr .int)
    (bound : Eval p e m.enter (.num n) m.enter)
    (elem : ai.ty = .array .int t) (clauses : Clauses p es xs)
    (space : (es ++ f :: rest).length ≤ n)
    (fail : Raises p f (before m n xs) z) (nz : m.blocks.size ≠ 0)
    (room : m.blocks.size < 2^31) (size : n < 2^32)
    (safe : escapesCleanup (raised m) k = false) (rt : m.constantFloor = none) :
    Rule γ p (.live (.exec (attempt del i ai e (es ++ f :: rest)) :: k) vs m)
      m iprop(emp) k vs (raisedPost m z) := by
  refine Rule.lift (exit := .raised (raised m)) (out := restored m z)
    (unwind type bound elem clauses space fail nz room size safe) ?_
  have tr : heap γ m ⊢ heap γ (restored m z) := by
    refine heap.transport (out := restored m z) ?_ rt
    intro j b h
    exact (preserve m z j (Array.getElem?_eq_some_iff.mp h).choose).trans h
  unfold raisedPost
  iintro ⟨H,-⟩
  ihave H := tr $$ H
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,reclaimed m z,exception_live m z⟩

end Theseus.Library.Dynamic.Rollback
