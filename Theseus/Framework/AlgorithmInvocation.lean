import Theseus.Framework.AlgorithmTraversal
import Theseus.Framework.AlgorithmOperators
import Theseus.Logic.Invocation
import Theseus.Logic.IndexedLifetime

/-! The public call borrows the iterators and just the searched data.
The caller keeps authority over the allocation and the rest of the heap.
Both cursor objects remain attached. The only changed cell is the current
pointer. The count is the number of equal elements, not an index. -/
noncomputable section
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Iter Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {p : Program} {d : Dict} {w : Range d} {m out : Memory}
  {k : Code} {vs : Stack} {xs : List Int}

structure Inputs (w : Range d) (m : Memory) (xs : List Int) : Prop where
  live : Live m w.owner
  left : Attached d m w.it
  right : Attached d m w.stop
  length : w.first + xs.length = w.last
  typed : ∀ x ∈ xs, d.kind.fits x
  small : xs.length ≤ 2147483647
  room : m.blocks.size + d.slots xs.length ≤ 2^31

def token (γ : GName) (w : Range d) (s : Cursor) (i : Nat) :=
  cell γ s.field s.generation d.ptr .live (.ptr (w.owner.addr i))

def borrowed (γ : GName) (w : Range d) (i : Nat) (xs : List Int) :=
  iprop(token γ w w.it i ∗ token γ w w.stop w.last ∗
    borrow γ (w.pos w.first) (xs.map Value.num))

def result (γ : GName) (w : Range d) (m : Memory) (xs : List Int) : Ensures :=
  fun e out word => iprop(⌜e = .value (.num (xs.count w.key)) ∧ word = [] ∧
    Changes m out (d.slots xs.length) (· = w.it.field.block) ∧
    ∃ b, Ready w out w.last b⌝ ∗ borrowed γ w w.last xs)

def call (γ : GName) (p : Program) (w : Range d) (m : Memory) (xs : List Int) (k : Code)
    (vs : Stack) :=
  Invocation γ p d.name [.loc w.it.loc,.loc w.stop.loc,.num w.key] m
    (borrowed γ w w.first xs) k vs (result γ w m xs)

structure Spec (p : Program) (d : Dict) : Prop where
  count : ∀ {γ m k vs} (w : Range d) (xs : List Int),
    Inputs w m xs → Object.Ordinary k → call γ p w m xs k vs

private theorem Inputs.inspect (h : Inputs w m xs) :
    heap γ m ∗ borrowed γ w w.first xs ⊢ ⌜∃ c, Suffix w m w.first xs c⌝ := by
  unfold borrowed token
  iintro ⟨W,L,R,B⟩
  ihave %left := Indexed.agreement $$ [$W $L]
  ihave %right := Indexed.agreement $$ [$W $R]
  ihave %data := borrow.slots $$ [$W $B]
  ipureintro
  obtain ⟨c,pointer⟩ := left
  have len := h.length
  exact ⟨c,⟨h.live.span (by omega) w.endBound,h.left,h.right,pointer,right⟩,
    h.length,fun j x idx => by
      have here := data j (.num x) (by rw [List.getElem?_map,idx]; rfl)
      simp only [Range.pos,w.ty] at here
      exact here⟩

theorem Final.restore (h : Final w m out) (γ : GName) :
    heap γ m ∗ token γ w w.it w.first ⊢ |==> (heap γ out ∗ token γ w w.it w.last) :=
  inventory.update h.frame (.element h.ends.choose_spec.pointer)

theorem Operations.generic (ops : Operations p d) (ok : Accepted p d) : Spec p d := by
  constructor
  intro γ m k vs w xs inputs phase info order stack hd
  apply Rule.inspect inputs.inspect
  rintro ⟨_,data⟩
  obtain ⟨out,done,run⟩ := ops.invoke (info := info) ok data inputs.small inputs.room phase hd
  let retired := Method.padded out (d.slots xs.length)
  have writes : Changes m retired (d.slots xs.length) (· = w.it.field.block) := by
    have effect := done.change.trans
      (Changes.holes out (d.slots xs.length) (· = w.it.field.block))
    rw [Nat.zero_add] at effect
    exact effect
  obtain ⟨b,last⟩ := done.ends
  have ready : Ready w retired w.last b :=
    last.transport (fun _ lt => Object.holes_at lt _) last.pointer.runtime
  refine Rule.lift (out := retired) (exit := .value (.num (xs.count w.key))) run ?_
  unfold result borrowed
  iintro ⟨W,L,R,B⟩
  imod done.restore γ $$ [$W $L] with ⟨W,L⟩
  imodintro
  iframe L R B
  isplitl [W]
  · iapply heap.transport _ ready.pointer.runtime $$ W
    intro j z present
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp present).choose _).trans present
  ipureintro
  exact ⟨rfl,rfl,writes,b,ready⟩

theorem Accepted.implementation (ok : Accepted p d) : Spec p d :=
  ok.provider.generic ok

theorem initLiteral (d : Dict) :
    (Hole.mk .initialize [0,0,0] d.zero 0).Run p m (.num 0) m := by
  have zero : literal (Dict.info d.sites.initial .int) 0 = .num 0 := by
    change convert .int 0 = _
    rfl
  rw [← zero]
  exact ⟨.plain Eval.lit,rfl⟩

end Theseus.Framework.Algorithm.Count
