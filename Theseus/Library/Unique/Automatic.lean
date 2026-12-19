import Theseus.Library.Unique.Public
import Theseus.Logic.ReturnRules

/-! Destination and sequencing of an automatic UniqueInt declaration.
The destination is reserved before caller-side argument evaluation.
Only the subsequent constructor step allocates the member. -/
namespace Theseus.Library.Unique

structure Fresh where
  bs : Array (Option Block)
  id : String
  sc : Scope
  rest : List Scope

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def loc : Addr := ⟨f.bs.size,0⟩
def site (m : Memory) : Site := ⟨f.id,f.bs.size,m.blocks.size⟩
def named : Scope :=
  {f.sc with names := (f.id,f.loc) :: f.sc.names, owned := f.bs.size :: f.sc.owned}

def reserved : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}

def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩
def scheduled := Memory.schedule f.named f.loc dtorName
def binding : Param := ⟨f.id,ty,false⟩

def stmt (i : Info) (ctor : String) (args : List Expr) :=
  Stmt.seq [.decl f.binding (.construct i ctor args)]

def tail (i : Info) (ctor : String) (k : Code) : Code :=
  .construct i ctor [0] :: .initLocal i f.binding f.loc :: k

def emptyTail (i : Info) (k : Code) : Code :=
  .construct i emptyName [] :: .initLocal i f.binding f.loc :: k

end Fresh

structure Pending (f : Fresh) (m : Memory) : Prop where
  nz : f.bs.size ≠ 0
  scopes : m.scopes = f.named :: f.rest
  root : m.blocks[f.bs.size]? = some (some f.reserved)
  runtime : m.constantFloor = none

structure Created (f : Fresh) (m out : Memory) (cost : Nat) (write : Nat → Prop) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = m.blocks.size + cost
  other : ∀ j : Nat, j < m.blocks.size → j ≠ f.bs.size → ¬write j → out.blocks[j]? = m.blocks[j]?
  retired : ∀ j : Nat, m.blocks.size < j → j < out.blocks.size → out.blocks[j]? = some none
  changed : ∀ (j : Nat) b, write j → m.blocks[j]? = some (some b) →
    ∃ cells, out.blocks[j]? = some (some {b with cells})

open Logic
variable {f : Fresh} {p : Program} {m : Memory} {i : Info} {k : Code} {vs : Stack}
  {ctor : String} {e : Expr}

theorem Pending.bound (h : Pending f m) : f.bs.size < m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp h.root).choose

theorem Fresh.pending (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    Pending f f.destination := ⟨nz,rfl,by simp [destination],rt⟩

theorem Fresh.prior (f : Fresh) {j : Nat} (lt : j < f.bs.size) :
    f.destination.blocks[j]? = f.bs[j]? := by
  simp [destination,Array.getElem?_push,Nat.ne_of_lt lt]

private theorem Fresh.reserve (room : f.bs.size < 2^31) :
    f.before.reserveLocal f.binding = .ok (f.destination,f.loc) := by
  have limit : ¬2147483648 ≤ f.bs.size := Nat.not_le_of_lt room
  simp [Memory.reserveLocal,Memory.reserve,before,limit]
  rfl

private theorem Fresh.start {args : List Expr} (room : f.bs.size < 2^31) :
    To p (.live (.exec (f.stmt i ctor args) :: k) vs f.before)
      (.live (.eval (.construct i ctor args) :: .initLocal i f.binding f.loc :: k) vs
        f.destination) := by
  refine Arguments.seq.trans (Segment.one ?_ rfl)
  change [startLocal f.binding (.construct i ctor args) k vs f.before] = _
  simp only [startLocal,f.reserve room]
  rfl

theorem Fresh.begin_arg (room : f.bs.size < 2^31) :
    To p (.live (.exec (f.stmt i ctor [e]) :: k) vs f.before)
      (.live (.eval e :: f.tail i ctor k) vs f.destination) := by
  refine (Fresh.start room).trans ?_
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[(e,0)]] at mem
    obtain rfl := List.mem_singleton.mp mem
    exact .refl

theorem Fresh.begin_empty (room : f.bs.size < 2^31) :
    To p (.live (.exec (f.stmt i emptyName []) :: k) vs f.before)
      (.live (f.emptyTail i k) vs f.destination) := by
  refine (Fresh.start room).trans ?_
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct => simp [ctorCode,emptyName,Fresh.emptyTail]; exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp [ctorCode,emptyName,Fresh.emptyTail]
    exact .refl

end Theseus.Library.Unique
