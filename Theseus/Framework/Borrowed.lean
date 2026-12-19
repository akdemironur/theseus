import Theseus.Logic.IndexedMethod
import Theseus.Library.Queue.ClientArray
import Theseus.Library.ScalarExit

/-! Contracts for automatic objects which borrow an ordinary int array.
    The interface has no fixed class, operation keys, state, layout,
    return policy or cost. Slots in the environment are append-only. -/
noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Instance where
  id : String
  root : Nat
  base : Nat
  size : Nat

def atSlot (j : Nat) : Addr := ⟨j,0⟩
def Instance.inside (r : Instance) (width j : Nat) := r.root ≤ j ∧ j ≤ r.root + width
def Instance.owns (r : Instance) (width j : Nat) := r.inside width j ∨ j = r.base

structure Family (α : Type) where
  cls : String
  ctor : String
  width : Nat
  cost : Nat
  init : Nat → α
  live : Instance → Memory → Prop
  own : Instance → GName → α → Assertion
  address : ∀ {r m}, live r m → m.address (.loc (atSlot r.root)) = .ok (.ptr (atSlot r.root))
  active : ∀ {r m}, live r m →
    ∃ b, m.blocks[r.root]? = some (some b) ∧ b.phase = .live
  bound : ∀ {r m}, live r m → r.root + width < m.blocks.size
  preserve : ∀ {r m out}, live r m →
    (∀ j, r.owns width j → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live r out

variable {α : Type} {F : Family α} {p : Program} {s : Scope} {r : Instance}
  {m out : Memory} {j n i : Nat} {id : String}

def Family.view (F : Family α) (r : Instance) : View α :=
  ⟨atSlot r.root,F.live r,F.own r,F.address⟩

def declare (s : Scope) (id : String) (n : Nat) : Scope :=
  {s with names := (id,atSlot n)::s.names,owned := n::s.owned}

def schedule (s : Scope) (id : String) (n : Nat) :=
  Memory.schedule (declare s id n) (atSlot n) ""

def destination (F : Family α) (m : Memory) (s : Scope) (id : String) : Memory :=
  let b : Block :=
    { storage := .auto, size := 1, ty := some (.record F.cls), fill := .uninit,
      cells := ∅, phase := .reserved, localDecl := some id }
  ⟨m.blocks.push (some b),[declare s id m.blocks.size,{}]⟩

structure Built (F : Family α) (m out : Memory) (s : Scope) (id : String) : Prop where
  scopes : out.scopes = [schedule s id m.blocks.size,{}]
  size : out.blocks.size = m.blocks.size + F.cost
  prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?
  retired : ∀ j, m.blocks.size + F.width < j → j < out.blocks.size → out.blocks[j]? = some none

structure Gone (F : Family α) (m out : Memory) (r : Instance) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  retired : ∀ j, r.inside F.width j → out.blocks[j]? = some none
  prior : ∀ j, ¬r.inside F.width j → out.blocks[j]? = m.blocks[j]?

def Build (p : Program) (F : Family α) := ∀ (r : Instance) (s : Scope) (m : Memory)
    γ (i : Info) a e k vs, m.scopes = [s,{}] → m.blocks.size = r.root →
    i.ty = .record F.cls →
    Eval p a (destination F m s r.id) (.ptr (atSlot r.base)) (destination F m s r.id) →
    Eval p e (destination F m s r.id) (.num r.size) (destination F m s r.id) →
    Range m (atSlot r.base) r.size → 0 < r.size → r.size ≤ 2^30 → r.root + F.cost ≤ 2^31 →
    Rule γ p (.live (.exec (.seq [.decl ⟨r.id,.record F.cls,false⟩ (.construct i F.ctor [a,e])]) :: k)
      vs m) m (slice γ (atSlot r.base) 0 (List.replicate r.size 0)) k vs
      (fun branch out ev => iprop(⌜branch = .fall ∧ ev = [] ∧ Built F m out s r.id ∧ F.live r out⌝ ∗
        F.own r γ (F.init r.size)))

def Destroy (p : Program) (F : Family α) := ∀ r γ x m k vs, F.live r m →
    Rule γ p (.live (.destroy "" (.loc (atSlot r.root)) :: k) vs m) m
      (F.own r γ x) k vs (fun branch out ev => iprop(∃ cells : List Int,
        ⌜branch = .fall ∧ ev = [] ∧ Gone F m out r ∧ cells.length = r.size⌝ ∗
        slice γ (atSlot r.base) 0 cells))

def noExtra (_ : GName) : Assertion := iprop(emp)
def reference (i : Nat) (x : Int) (γ : GName) := integer γ (atSlot i) 0 x

structure ValueMethod (α : Type) where
  name : String
  cost : Nat
  next : Nat → α → Int → α
  result : Nat → α → Int → Value

structure RefMethod (α : Type) extends ValueMethod α where
  write : Nat → α → Int → Int

structure Observer (α : Type) where
  name : String
  cost : Nat
  result : Nat → α → Int

def Pass (p : Program) (F : Family α) (op : ValueMethod α) :=
  ∀ (r : Instance) x z, Fits z → ∃ W, (∀ i, W i → r.owns F.width i) ∧
    Indexed.Method p op.name (F.view r) [.num z] x (op.next r.size x z)
      (op.result r.size x z) op.cost W noExtra noExtra

def Output (p : Program) (F : Family α) (op : RefMethod α) :=
  ∀ (r : Instance) x i z, ¬ r.owns F.width i → ∃ W, (∀ j, W j → r.owns F.width j ∨ j = i) ∧
    Indexed.Method p op.name (F.view r) [.loc (atSlot i)] x (op.next r.size x z)
      (op.result r.size x z) op.cost W (reference i z) (reference i (op.write r.size x z))

def Query (p : Program) (F : Family α) (op : Observer α) :=
  ∀ r x, Indexed.Method p op.name (F.view r) [] x x (.num (op.result r.size x))
    op.cost (fun _ => False) noExtra noExtra

structure Protocol (α : Type) where
  family : Family α
  values : List (ValueMethod α)
  refs : List (RefMethod α)
  observers : List (Observer α)

structure Contract (p : Program) (api : Protocol α) : Prop where
  build : Build p api.family
  destroy : Destroy p api.family
  pass : ∀ op ∈ api.values, Pass p api.family op
  output : ∀ op ∈ api.refs, Output p api.family op
  query : ∀ op ∈ api.observers, Query p api.family op

end Theseus.Framework.Borrowed
