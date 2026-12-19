import Theseus.Library.Queue.Automatic
import Theseus.Library.QueueAPI
import Theseus.Logic.IndexedMethod

/-! Client-facing contracts for a FIFO borrowing a contiguous slice.
The implementation chooses the representation once for all operations.
The physical footprint is public so the caller can compose storage
limits and prove that object lifetimes end at scope exit. -/
noncomputable section
namespace Theseus.Library.Queue
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Constructed (f : Fresh) (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  size : out.blocks.size = f.bs.size + 8
  prior : ∀ j, j < f.bs.size → out.blocks[j]? = f.bs[j]?
  retired : ∀ j, f.bs.size + 5 ≤ j → j < out.blocks.size → out.blocks[j]? = some none

structure Destroyed (s : Site) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  retired : ∀ j, s.ownsBlock j → out.blocks[j]? = some none
  same : ∀ j, ¬s.ownsBlock j → out.blocks[j]? = m.blocks[j]?

structure View where
  live : Site → Nat → Memory → Prop
  own : Site → Nat → Nat → GName → List Int → Assertion
  address : ∀ {s n m}, live s n m → m.address (.loc s.loc) = .ok (.ptr s.loc)
  active : ∀ {s n m}, live s n m →
    ∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live
  range : ∀ {s n m}, live s n m → Range m s.base n
  borrowed : ∀ {s n m}, live s n m → s.base.block < s.root
  bound : ∀ {s n m}, live s n m → s.root + 4 < m.blocks.size
  preserve : ∀ {s n m out}, live s n m →
    (∀ j, s.ownsBlock j ∨ j = s.base.block → out.blocks[j]? = m.blocks[j]?) →
    out.constantFloor = none → live s n out
  frame : ∀ {s n m out d W}, live s n m → Changes m out d W →
    (∀ j, s.ownsBlock j → ¬W j) → live s n out

theorem View.extend {s : Site} {n : Nat} {m out : Memory} (V : View) (h : V.live s n m)
    (keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : V.live s n out := by
  apply V.preserve h _ rt
  rintro j (inside|rfl)
  · exact keep j (Nat.lt_of_le_of_lt inside.2 (V.bound h))
  · have := V.bound h
    have := V.borrowed h
    exact keep _ (by omega)

def View.obj (V : View) (s : Site) (g n : Nat) : Indexed.View (List Int) :=
  ⟨s.loc,V.live s n,V.own s g n,V.address⟩

def unitR (_ : GName) : Assertion := iprop(emp)
def output (a : Addr) (g : Nat) (x : Int) (γ : GName) := integer γ a g x

def pushes (n : Nat) (xs : List Int) (x : Int) := if xs.length < n then xs ++ [x] else xs
def popped (xs : List Int) (old : Int) := xs.headD old

def pushWrites (s : Site) (n : Nat) (xs : List Int) (j : Nat) :=
  xs.length < n ∧ (s.ownsBlock j ∨ j = s.base.block)

def popWrites (s : Site) (a : Addr) (xs : List Int) (j : Nat) :=
  xs ≠ [] ∧ (s.ownsBlock j ∨ j = a.block)

def PushWith (J : Judgment) (p : Program) (V : View) : Prop :=
  ∀ s g n xs x, Fits x →
    Indexed.Method p pushName (V.obj s g n) [.num x] xs (pushes n xs x)
      (boolean (decide (xs.length < n))) 2 (pushWrites s n xs) unitR unitR J

def PopWith (J : Judgment) (p : Program) (V : View) : Prop :=
  ∀ (s : Site) g n (xs : List Int) a h old, s.outside a →
    Indexed.Method p popName (V.obj s g n) [.loc a] xs xs.tail
      (boolean (!xs.isEmpty)) 1 (popWrites s a xs) (output a h old) (output a h (popped xs old)) J

def SizeWith (J : Judgment) (p : Program) (V : View) : Prop :=
  ∀ s g n (xs : List Int),
    Indexed.Method p sizeName (V.obj s g n) [] xs xs (.num xs.length) 1
      (fun _ => False) unitR unitR J

def ConstructWith (J : Judgment) (p : Program) (V : View) : Prop :=
  ∀ (f : Fresh) γ g (cells : List Int) (i : Info) arg cap k vs, i.ty = ty →
    Eval p arg f.destination (.ptr f.base) f.destination →
    Eval p cap f.destination (.num cells.length) f.destination →
    Range f.before f.base cells.length → 0 < cells.length → cells.length ≤ 2^30 →
    f.bs.size + 8 ≤ 2^31 →
    J γ p (.live (.exec (f.stmt i arg cap) :: k) vs f.before) f.before
      (slice γ f.base g cells) k vs (fun e out ev => iprop(
        ⌜e = .fall ∧ ev = [] ∧ Constructed f out ∧ V.live f.site cells.length out⌝ ∗
        V.own f.site g cells.length γ []))

def DestroyWith (J : Judgment) (p : Program) (V : View) : Prop :=
  ∀ (s : Site) γ g n xs m k vs, V.live s n m →
    J γ p (.live (.destroy "" (.loc s.loc) :: k) vs m) m (V.own s g n γ xs) k vs
      (fun e out ev => iprop(∃ cells : List Int,
        ⌜e = .fall ∧ ev = [] ∧ Destroyed s m out ∧ cells.length = n ∧ Range out s.base n⌝ ∗
        slice γ s.base g cells))

def Push (p : Program) (V : View) := PushWith Rule p V
def Pop (p : Program) (V : View) := PopWith Rule p V
def Size (p : Program) (V : View) := SizeWith Rule p V
def Construct (p : Program) (V : View) := ConstructWith Rule p V
def Destroy (p : Program) (V : View) := DestroyWith Rule p V

structure Spec (p : Program) (V : View) : Prop where
  construct : Construct p V
  push : Push p V
  pop : Pop p V
  size : Size p V
  destroy : Destroy p V

/-- The same five contracts also expose a path made of sequential
instructions. The caller decides how other threads may intervene. -/
structure CertifiedSpec (p : Program) (V : View) : Prop where
  construct : ConstructWith Certified p V
  push : PushWith Certified p V
  pop : PopWith Certified p V
  size : SizeWith Certified p V
  destroy : DestroyWith Certified p V

theorem CertifiedSpec.sequential {p : Program} {V : View} (spec : CertifiedSpec p V) : Spec p V where
  construct f γ g cells i arg cap k vs type ptr count r pos limit room :=
    (spec.construct f γ g cells i arg cap k vs type ptr count r pos limit room).rule
  push s g n xs x fits := (spec.push s g n xs x fits).rule
  pop s g n xs a h old outside := (spec.pop s g n xs a h old outside).rule
  size s g n xs := (spec.size s g n xs).rule
  destroy s γ g n xs m k vs live := (spec.destroy s γ g n xs m k vs live).rule

end Theseus.Library.Queue
