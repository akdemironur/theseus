import Theseus.LifetimeLaunch
import Theseus.LifetimeReturn
import Theseus.LifetimeDrain

/-! A constructor is proved against arbitrary calling contexts. The two
continuations expose the pending register on success and the end of the
failed object on propagation. Neither requires a future trace as input.
All allocation inequalities refer to the core's LP64 allocation guard. -/
namespace Theseus.Lifetime

def bill (m : Memory) (q : Queue) := m.blocks.size + 3 * q.length

def OnlyMembers (q : Queue) := ∀ x ∈ q, x.block.storage = .member

def Clear (k : Code) := ∀ ex, ¬ EscapesCleanup ex k

def Preserved (start out : Memory) (a : Addr) :=
  ∀ i, i < start.blocks.size → i ≠ a.block → out.blocks[i]? = start.blocks[i]?

/-- The exception travels through all ancestor frames unchanged. -/
def Raised (g : Addr) (m : Memory) (ex : ExceptionObject) :=
  ∃ v : Addr, ex.loc = .loc v ∧ v.block ≠ g.block ∧ m.blocks[v.block]? = some (some caughtBlock)

/-- During failure the only writes to old objects are to the shared
scalar and the current construction target. -/
def Outside (start out : Memory) (a g : Addr) :=
  ∀ i, i ≠ a.block → i ≠ g.block → ∀ b, start.blocks[i]? = some (some b) →
    out.blocks[i]? = some (some b)

def Newer (start : Memory) (qs : Queue) :=
  ∀ i ∈ ids qs, start.blocks.size ≤ i

structure Request (p : Program) (n : String) (cost : Nat) where
  start : Memory
  g : Addr
  a : Addr
  b : Block
  s : Scope
  ss : List Scope
  k : Code
  q : Queue
  world : World p g start q
  members : OnlyMembers q
  site : Site start n a b s ss k
  later : g.block < a.block
  clear : Clear k
  room : bill start q + cost ≤ 2^31

variable {p : Program} {n : String} {cost : Nat} {allow : Bool}

def Request.outer (r : Request p n cost) := claim r.b r.a r.s :: r.ss

def Request.success (r : Request p n cost) (allow : Bool) :=
  ∀ (out : Memory) (fs : List Member) (bytes : Nat) (kids : Queue) (acts : Actions),
    let b := opened r.b fs bytes
    World p r.g out (kids ++ r.q) → out.scopes = r.outer →
    out.blocks[r.a.block]? = some (some b) →
    Preserved r.start out r.a → r.start.blocks.size ≤ out.blocks.size →
    Newer r.start kids → bill out (kids ++ r.q) + 3 ≤ bill r.start r.q + cost →
    Describes p allow ⟨r.a,dtor n,{b with phase := .live, scalarPrefix := none}⟩ →
    Matches kids fs acts → Forest p allow kids acts →
    Safe p false (kids ++ r.q) (.live (.register (dtor n) (.loc r.a) :: r.k) [] out)

def Request.failure (r : Request p n cost) :=
  ∀ (out : Memory) (ex : ExceptionObject) (fs : List Member) (bytes : Nat),
    World p r.g out r.q → out.scopes = r.outer →
    out.blocks[r.a.block]? = some (some (opened r.b fs bytes)) →
    Outside r.start out r.a r.g → bill out r.q ≤ bill r.start r.q + cost →
    Raised r.g out ex →
    Safe p true r.q (.live (.endObject (.loc r.a) :: .propagate ex :: r.k) [] out)

def Builds (p : Program) (allow : Bool) (n : String) (cost : Nat) (ok : Prop) :=
  ∀ r : Request p n cost, (ok → r.success allow) → r.failure →
    Safe p false r.q (.live (.eval (make n) :: r.k) [] r.start)

/-- At each field boundary the owner has a completed prefix with a
semantic cleanup forest and a disjoint suffix of untouched slots. -/
structure Cursor (r : Request p n cost) (allow : Bool) (ns : List String) (left : Nat) where
  m : Memory
  b : Block
  bytes : Nat
  j : Nat
  i : Nat
  first : List Member
  rest : List Member
  kids : Queue
  acts : Actions
  world : World p r.g m (kids ++ r.q)
  active : Active m n r.a b j r.outer
  shape : b = opened r.b (first ++ rest) bytes
  unique : (b.fields.map Member.id).Nodup
  plain : ∀ child ∈ ns, ordinary child = true
  slots : Slots m r.a i ns rest
  range : r.start.blocks.size ≤ i
  limit : j = i + ns.length
  frame : Preserved r.start m r.a
  newer : Newer r.start kids
  matchesPrefix : Matches kids first acts
  forest : Forest p allow kids acts
  budget : bill m (kids ++ r.q) + left + 4 ≤ bill r.start r.q + cost

variable {r : Request p n cost} {ns : List String} {left : Nat} {m out : Memory}
  {g a : Addr} {q : Queue} {ex : ExceptionObject} {k : Code}

theorem Clear.cons (h : Clear k) {cmd : Instr} (no : ∀ ex, cmd ≠ .propagate ex) :
    Clear (cmd :: k) := by
  intro e esc
  cases esc with
  | pending => exact no _ rfl
  | past _ esc => exact h _ esc

theorem Clear.body (h : Clear k) (n : String) (a : Addr) (ns : List String) (fail : Bool) :
    Clear (bodyCode ns fail ++ callTail n a k) := by
  induction ns with
  | nil =>
    exact (((h.cons (cmd := .register _ _) (by simp)).cons (cmd := .drop) (by simp)).cons
      (cmd := .endCall _ _) (by simp)).cons (cmd := .exec _) (by simp)
  | cons _ _ ih => exact ih.cons (cmd := .exec _) (by simp)

theorem Forest.members {acts} (h : Forest p allow q acts) : OnlyMembers q := by
  induction h with
  | nil => simp [OnlyMembers]
  | push _ kind _ _ _ ih1 ih2 =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | rest
    · exact kind
    · rcases List.mem_append.mp rest with mem | mem
      · exact ih1 _ mem
      · exact ih2 _ mem

theorem Cursor.members (c : Cursor r allow ns left) : OnlyMembers (c.kids ++ r.q) := by
  intro x hx
  rcases List.mem_append.mp hx with mem | mem
  · exact c.forest.members x mem
  · exact r.members x mem

theorem Cursor.early (c : Cursor r allow ns left) : r.a.block < c.i :=
  Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp r.site.present).choose c.range

theorem Cursor.fits (c : Cursor r allow ns left) : c.j < c.m.blocks.size :=
  (Array.getElem?_eq_some_iff.mp c.active.ptr).choose

theorem Cursor.sep (c : Cursor r allow ns left) : c.j ∉ ids (c.kids ++ r.q) := by
  intro mem
  obtain ⟨x, hit, eq⟩ := List.mem_map.mp mem
  have here := c.world.pending.get x hit
  rw [eq, c.active.ptr] at here
  have st := c.members x hit
  rw [← Option.some.inj (Option.some.inj here)] at st
  contradiction

theorem Raised.keep (h : Raised g m ex)
    (same : ∀ i, i ≠ g.block → m.blocks[i]? = some (some caughtBlock) →
      out.blocks[i]? = some (some caughtBlock)) : Raised g out ex := by
  obtain ⟨v, loc, ne, here⟩ := h
  exact ⟨_,loc,ne,same _ ne here⟩

theorem Raised.noDtor (h : Raised g m ex) : exceptionDtor m ex = none := by
  obtain ⟨v, loc, _, here⟩ := h
  simp [exceptionDtor,loc,here,caughtBlock]

theorem Preserved.outside (h : Preserved m out a) : Outside m out a g := by
  intro i ne _ b here
  exact (h i (Array.getElem?_eq_some_iff.mp here).choose ne).trans here

end Theseus.Lifetime
