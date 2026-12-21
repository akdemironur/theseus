import AccumulatorClient
import OwnerLifetime

/-! The same open client for both include orders. The inner scope
    consumes only fresh blocks. The outer object stays in the frame
    until the last observer and its implicit destructor. -/
noncomputable section
namespace Combined
open Theseus Theseus.Logic Theseus.Library Theseus.Logic.Indexed Iris Iris.BI
open Unique.Caller (allocate null lit)
local bi (IProp CppGF)

def pos (s : String) := "examples/deterministic/combined.cpp:" ++ s
def reject (s : String) (n : Int) := Stmt.block [.ret (some (lit (pos s) n))]
def test : Accumulator.Client.Check :=
  ⟨true,pos "5:7",pos "5:8",reject "5:32" 1⟩
def total : Accumulator.Client.Plan :=
  ⟨"d37",pos "4:15",pos "4:21",6,[test],pos "11:10"⟩
def move : Owner.Client.Test :=
  ⟨true,pos "9:9",pos "9:10",pos "9:29",reject "9:47" 2⟩

def src (m : Memory) : Unique.Site := ⟨"d38",m.blocks.size,m.blocks.size+2⟩
def dst (m : Memory) : Unique.Site := ⟨"d39",m.blocks.size+5,m.blocks.size+6⟩
def held (m : Memory) : Unique.Holding := some (m.blocks.size+1,17)

def make (ctor id loc : String) (arg : Expr) :=
  Stmt.seq [.decl ⟨id,Owner.Client.ty,false⟩ (.construct
    ⟨Owner.Client.ty,.prvalue,pos loc⟩ ctor [arg])]
def first (ctor : String) :=
  make ctor "d38" "7:15" (allocate (pos "7:22") (pos "7:30") 17)
def second (ctor : String) := make ctor "d39" "8:15" (null (pos "8:24"))
def inner (b : Owner.Names) (ctor : String) :=
  Stmt.block [first ctor,second ctor,move.stmt b "d38" "d39"]

def main (a : Accumulator.Client.Names) (b : Owner.Names) (ctor : String) :=
  Stmt.block [.seq [total.declare a],test.stmt a total.id,inner b ctor,
    .ret (some (Accumulator.Client.getCall a total.id total.getLoc))]

structure Started (b : Owner.Names) (W : Owner.View) (m out : Memory) : Prop where
  left : Owner.Client.localAt out (src m)
  right : Owner.Client.localAt out (dst m)
  full : W.supports out (src m) (some (m.blocks.size+1))
  empty : W.supports out (dst m) none
  scopes : out.scopes = Owner.Client.scope b (src m) (dst m) :: m.scopes
  size : out.blocks.size = m.blocks.size + 9
  prior : ∀ i, i < m.blocks.size → out.blocks[i]? = m.blocks[i]?
  retired : ∀ i, m.blocks.size ≤ i → i < out.blocks.size →
    ¬ (src m).ownsBlock i → ¬ (dst m).ownsBlock i → i ≠ m.blocks.size+1 →
    out.blocks[i]? = some none

def declared (b : Owner.Names) (W : Owner.View) (γ : GName) (m : Memory) : Ensures :=
  fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ Started b W m out⌝ ∗
    W.own γ (src m) (held m) ∗ W.own γ (dst m) none)

def Declare (p : Program) (b : Owner.Names) (ctor : String) (W : Owner.View) : Prop :=
  ∀ γ m k vs, m.blocks[0]? = some none → m.constantFloor = none → Object.Ordinary k →
    m.blocks.size + 9 ≤ 2^31 →
    Rule γ p (.live (.exec (first ctor) :: .exec (second ctor) :: k) vs m.enter)
      m.enter iprop(emp) k vs (declared b W γ m)

def Stable {S : Type} (V : Accumulator.View S) :=
  ∀ {m out : Memory} {s}, V.supports m s → Changes m out 12 (fun _ => False) → V.supports out s
