import Imported
import Theseus.Behavior

/-! The representation below uses the LP64 fields of mini_vector.hpp.
An item denotes a Tracked created by scalar new. Its root and two members
are distinct blocks. These allocations start at generation zero and are
never reused. Released references cannot name the new copies. -/
namespace Theseus.Library.Mini

structure Item where
  root : Nat
  value : Int
  deriving Repr, DecidableEq

structure Site where
  id : String
  root : Nat
  deriving Repr, DecidableEq

structure Plan where
  id : String
  root : Nat
  deriving Repr, DecidableEq

structure State where
  plan : Plan
  table : Nat
  items : List Item
  cap : Nat
  deriving Repr, DecidableEq

structure Budget where
  allocations : Int
  copies : Int
  destroyed : Int
  deriving Repr, DecidableEq

def limit : Nat := 1048576
def cls := "MiniVector"
def ty := Ty.record cls
def planCls := "GrowthPlan"
def planTy := Ty.record planCls
def trackedCls := "Tracked"
def trackedTy := Ty.record trackedCls
def ptrTy := Ty.ptr trackedTy
def tableTy := Ty.ptr ptrTy
def trackedDtorName := "_ZN7TrackedD1Ev"
def dtorName := "_ZN10MiniVectorD1Ev"

def Item.loc (x : Item) : Addr := ⟨x.root,0⟩
def Site.loc (s : Site) : Addr := ⟨s.root,0⟩
def Plan.loc (q : Plan) : Addr := ⟨q.root,0⟩
def Item.owns (x : Item) (j : Nat) := x.root ≤ j ∧ j ≤ x.root+2
def Site.owns (s : Site) (j : Nat) := s.root ≤ j ∧ j ≤ s.root+4
def Plan.owns (q : Plan) (j : Nat) := q.root ≤ j ∧ j ≤ q.root+3
def values (xs : List Item) := xs.map Item.value
def slots (xs : List Item) (cap : Nat) : List Addr :=
  xs.map Item.loc ++ List.replicate (cap-xs.length) .null
def inside (xs : List Item) (j : Nat) := ∃ x ∈ xs, x.owns j
def separated (xs : List Item) := xs.Pairwise (fun a b => ∀ j, a.owns j → ¬b.owns j)
def State.ptr (q : State) : Addr := ⟨q.table,0⟩
def State.size (q : State) := q.items.length
def State.contents (q : State) := values q.items
def State.dynamic (q : State) (j : Nat) := (q.cap ≠ 0 ∧ q.table = j) ∨ inside q.items j
def State.owns (q : State) (s : Site) (j : Nat) := s.owns j ∨ q.dynamic j
def State.touches (q : State) (s : Site) (j : Nat) := q.owns s j ∨ q.plan.owns j

def Item.entry (x : Item) : RollbackTrace.Event := .entered ⟨x.loc,0,trackedDtorName⟩
def releases (xs : List Item) := xs.reverse.map Item.entry
def Site.entry (s : Site) : RollbackTrace.Event := .entered ⟨s.loc,0,dtorName⟩
def Plan.allocations (q : Plan) : Addr := ⟨q.root+1,0⟩
def Plan.copies (q : Plan) : Addr := ⟨q.root+2,0⟩
def Plan.destroyed (q : Plan) : Addr := ⟨q.root+3,0⟩
def Plan.header (q : Plan) (phase := Phase.live) : Block :=
  {storage := .auto, size := 1, ty := some planTy, fill := .uninit, cells := ∅
   localDecl := some q.id, phase, recordBytes := 12
   fields := [⟨"field:GrowthPlan/allocations",false,some q.allocations,0⟩,⟨"field:GrowthPlan/copies",false,some q.copies,4⟩,
     ⟨"field:GrowthPlan/destroyed",false,some q.destroyed,8⟩]}

def Site.plan (s : Site) : Addr := ⟨s.root+1,0⟩
def Site.data (s : Site) : Addr := ⟨s.root+2,0⟩
def Site.count (s : Site) : Addr := ⟨s.root+3,0⟩
def Site.capacity (s : Site) : Addr := ⟨s.root+4,0⟩
def Site.header (s : Site) (phase := Phase.live) : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   localDecl := some s.id, phase, recordBytes := 24
   fields := [⟨"field:MiniVector/plan",false,some s.plan,0⟩,⟨"field:MiniVector/data",false,some s.data,8⟩,
     ⟨"field:MiniVector/n",false,some s.count,16⟩,⟨"field:MiniVector/cap",false,some s.capacity,20⟩]}

def Item.payload (x : Item) : Addr := ⟨x.root+1,0⟩
def Item.plan (x : Item) : Addr := ⟨x.root+2,0⟩
def Item.header (x : Item) (phase := Phase.live) : Block :=
  {storage := .dynamic false, size := 1, ty := some trackedTy, fill := .uninit, cells := ∅
   phase, recordBytes := 16, destructor := some trackedDtorName
   fields := [⟨"field:Tracked/value",false,some x.payload,0⟩,⟨"field:Tracked/plan",false,some x.plan,8⟩]}

end Theseus.Library.Mini

namespace App
open Theseus Library.Mini
open Theseus.RollbackTrace (Event)

abbrev Vector := Theseus.Library.Mini.State

def signed (x : Int) := -2147483648 ≤ x ∧ x ≤ 2147483647

def allowed (xs : List Int) (b d : Int) :=
  1 ≤ xs.length ∧ xs.length < limit ∧ (∀ x ∈ xs, signed x) ∧ signed b ∧ signed d

def fieldBlock (root offset : Nat) (t : Ty) (v : Value) : Block :=
  {storage := .member, size := 1, ty := some t, fill := .uninit
   position := some (root,offset), cells := (∅ : Std.TreeMap Nat Value).insert 0 v}

def present (m : Memory) (j : Nat) (block : Block) := m.blocks[j]? = some (some block)

def planAt (m : Memory) (r : Plan) (b d : Int) :=
  r.root ≠ 0 ∧ present m r.root (r.header .live) ∧
  present m (r.root+1) (fieldBlock r.root 0 .int (.num (-1))) ∧
  present m (r.root+2) (fieldBlock r.root 4 .int (.num b)) ∧
  present m (r.root+3) (fieldBlock r.root 8 .int (.num d))

def itemAt (m : Memory) (r : Plan) (x : Item) :=
  x.root ≠ 0 ∧ present m x.root (x.header .live) ∧
  present m (x.root+1) (fieldBlock x.root 0 .int (.num x.value)) ∧
  present m (x.root+2) (fieldBlock x.root 8 (.ptr planTy) (.ptr r.loc))

def tableAt (m : Memory) (q : Vector) :=
  q.table ≠ 0 ∧ ∃ b : Block, present m q.table b ∧ b.storage = .dynamic true ∧
    b.ty = some ptrTy ∧ b.size = q.cap ∧ b.phase = .live ∧ b.generation = 0 ∧
    b.scalarPrefix = none ∧ b.elements = none ∧ b.fields = [] ∧ b.pending = none ∧
    b.whole = none ∧ b.destructor = none ∧ b.derivedRoot = none ∧
    ∀ i a, (slots q.items q.cap)[i]? = some a → b.cells.getD i b.fill = .ptr a

def vectorAt (m : Memory) (s : Site) (q : Vector) :=
  s.root ≠ 0 ∧ present m s.root (s.header .live) ∧
  present m (s.root+1) (fieldBlock s.root 0 (.ptr planTy) (.ptr q.plan.loc)) ∧
  present m (s.root+2) (fieldBlock s.root 8 tableTy (.ptr q.ptr)) ∧
  present m (s.root+3) (fieldBlock s.root 16 .int (.num q.size)) ∧
  present m (s.root+4) (fieldBlock s.root 20 .int (.num q.cap)) ∧
  tableAt m q ∧ (∀ x ∈ q.items, itemAt m q.plan x) ∧
  separated q.items ∧ ¬inside q.items q.table ∧
  (∀ j, q.owns s j → ¬q.plan.owns j) ∧ (∀ j, s.owns j → ¬q.dynamic j)

-- No spare capacity. All copy budgets are allowed. Allocation is unlimited.
-- at uses two slots, push_back two more and growth at most 24 + 9*n.
def entry (m : Memory) (s : Site) (q : Vector) (xs : List Int) (b d : Int) :=
  q.contents = xs ∧ q.size = q.cap ∧ vectorAt m s q ∧ planAt m q.plan b d ∧
  m.blocks[0]? = some none ∧ m.constantFloor = none ∧
  m.blocks.size + 9*q.size + 28 ≤ 2^31

def exception (j : Nat) : ExceptionObject := ⟨.int,.loc ⟨j,0⟩⟩

def caller (k : Code) :=
  (∀ m v, dispatchPhase m v k = v) ∧ ∀ j, ¬EscapesCleanup (exception j) k

def frame (m out : Memory) (writes fresh : Nat → Prop) :=
  out.scopes = m.scopes ∧
  (∀ j, j < m.blocks.size → ¬writes j → out.blocks[j]? = m.blocks[j]?) ∧
  ∀ j, m.blocks.size ≤ j → j < out.blocks.size → ¬fresh j → out.blocks[j]? = some none

-- Identities relative to this call's entry, never to a particular test run.
-- After setup the temporary starts at +7. The first copy starts at +19
-- and every completed append uses seven more machine blocks.
def temporary (m : Memory) : Event := .entered ⟨⟨m.blocks.size+7,0⟩,0,dtorName⟩
def copied (m : Memory) (i : Nat) : Event :=
  .entered ⟨⟨m.blocks.size+19+7*i,0⟩,0,trackedDtorName⟩
def rollback (m : Memory) (count : Nat) :=
  temporary m :: (List.range count).reverse.map (copied m)

def error72 : Block :=
  {storage := .exception, ty := some .int, size := 1, fill := .uninit
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 72)}

def effects (m : Memory) (s : Site) (q : Vector) (xs : List Int) (b d : Int)
    (k : Code) (vs : Stack) (stop : Theseus.State) (events : List Event) : Prop :=
  if 0 ≤ b ∧ b ≤ xs.length then
    ∃ out j, stop = .live (.propagate (exception j) :: k) vs out ∧
      events = rollback m b.toNat ∧ vectorAt out s q ∧
      planAt out q.plan 0 (min 2147483647 (d+b)) ∧
      m.blocks.size ≤ j ∧ present out j error72 ∧ frame m out q.plan.owns (Eq j)
  else
    ∃ out next, stop = .live k (.unit :: vs) out ∧
      events = releases q.items ++ [temporary m] ∧ vectorAt out s next ∧
      next.contents = xs ++ xs.take 1 ∧ next.cap = min (2*xs.length) limit ∧
      next.plan = q.plan ∧ (∀ j, next.dynamic j → m.blocks.size ≤ j) ∧
      (∀ j, q.dynamic j → out.blocks[j]? = some none) ∧
      planAt out q.plan (if b < 0 then b else b - (xs.length+1 : Nat))
        (min 2147483647 (d+xs.length)) ∧ frame m out (q.touches s) next.dynamic

-- Concatenate exactly the observations made before the caller's cut.
def observed (ρ : Nat → Theseus.State) : Nat → List Event
  | 0 => []
  | n+1 => RollbackTrace.observe (ρ 0) (ρ 1) ++ observed (fun i => ρ (i+1)) n

def Claim (p : Program) : Prop :=
  (∀ xs b d, allowed xs b d → ∃ m s q stack,
    entry m s q xs b d ∧ caller [] ∧ gather [0] stack = ([.loc s.loc],[])) ∧
  ∀ xs b d m s q i k vs order stack,
    allowed xs b d → entry m s q xs b d → caller k → gather order stack = ([.loc s.loc],vs) →
    let start := Theseus.State.live (.invoke i symbol order :: k) stack m
    (∃ ρ, Behavior.Run p start ρ) ∧
    ∀ ρ, Behavior.Run p start ρ → ∃ n,
      (∀ t < n, Step p .all (ρ t) (ρ (t+1))) ∧ effects m s q xs b d k vs (ρ n) (observed ρ n)

end App
