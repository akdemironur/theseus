import Theseus.Library.Ring.Contract
import Theseus.Logic.SliceDistance

/-! Client-visible declaration and lifetime requirements. The root is
reserved first. The default argument temporary takes the next slot.
Five member blocks and three scalar parameters follow. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

structure Fresh where
  bs : Array (Option Block)
  sc : Scope
  rest : List Scope
  id : String
  base : Addr
  gen : Nat

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def atSlot (j : Nat) : Addr := ⟨f.bs.size + j,0⟩

def site : Site :=
  let counts : Counts := ⟨f.atSlot 0,f.atSlot 3,f.atSlot 4,0,0⟩
  let indices : Indices := ⟨counts,f.atSlot 5,0,by simp [atSlot,counts]⟩
  ⟨indices,f.atSlot 2,0,f.atSlot 6,f.base,f.gen,by simp [atSlot,indices,counts],
    by simp [atSlot,indices,counts]⟩

def scheduled : Scope :=
  {f.sc with
    names := (f.id,f.site.loc) :: f.sc.names
    owned := f.bs.size :: f.sc.owned
    exits := ("",.loc f.site.loc) :: f.sc.exits}

def binding : Param := ⟨f.id,.record ringName,false⟩

def defaultArg : Expr :=
  .construct ⟨.record popperName,.prvalue,
    "third_party/ring-span-lite/include/nonstd/ring_span.hpp:502:27"⟩ "zero" []

def stmt (i : Info) (left right : Expr) : Stmt :=
  .seq [.decl f.binding (.cleanup i (.construct i ctorName [left,right,defaultArg]))]

/-- Pointer expressions can be evaluated on either side of materializing
the default popper. The destination shadows its own name during evaluation. -/
structure Ambient (m : Memory) : Prop where
  present : ∀ j, j < f.bs.size → m.blocks[j]? = f.bs[j]?
  lookup : ∀ name, name ≠ f.id → m.lookup name = f.before.lookup name
  runtime : m.constantFloor = none

def Arguments (p : Program) (n : Nat) (left right : Expr) : Prop :=
  ∀ m, f.Ambient m → Eval p left m (.ptr f.base) m ∧
    Eval p right m (.ptr (advance f.base n)) m

def events : Logic.Word := [.adopted ⟨f.site.popper,0,""⟩]

structure Constructed (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  size : out.blocks.size = f.bs.size + 10
  prior : ∀ j, j < f.bs.size → out.blocks[j]? = f.bs[j]?
  temporary : out.blocks[f.bs.size+1]? = some none
  params : ∀ j, f.bs.size + 7 ≤ j → j < out.blocks.size → out.blocks[j]? = some none

end Fresh
end Theseus.Library.Ring
