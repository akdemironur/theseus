import Theseus.Library.IntList.Model
import Theseus.Logic.ReturnRules

/-! Public layout-independent effects for the automatic IntList object.
A no-argument constructor uses a root, a head and one receiver slot. -/
namespace Theseus.Library.IntList

structure Fresh where
  bs : Array (Option Block)
  id : String
  sc : Scope
  rest : List Scope

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def site : Site := ⟨f.id,f.bs.size⟩
def named : Scope :=
  {f.sc with names := (f.id,f.site.loc) :: f.sc.names, owned := f.bs.size :: f.sc.owned}
def scheduled := Memory.schedule f.named f.site.loc dtorName
def binding : Param := ⟨f.id,ty,false⟩
def stmt (i : Info) := Stmt.seq [.decl f.binding (.construct i ctorName [])]

end Fresh

structure Created (f : Fresh) (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = f.bs.size + 3
  retired : out.blocks[f.bs.size+2]? = some none
  other : ∀ j : Nat, j < f.bs.size → out.blocks[j]? = f.bs[j]?

structure Destroyed (s : Site) (xs : List Node) (m out : Memory) : Prop where
  scopes : out.scopes = m.scopes
  runtime : out.constantFloor = none
  size : out.blocks.size = m.blocks.size + 2 + xs.length
  retired : ∀ j : Nat, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  expired : ∀ j : Nat, footprint s xs j → out.blocks[j]? = some none
  other : ∀ j : Nat, j < m.blocks.size → ¬ footprint s xs j → out.blocks[j]? = m.blocks[j]?

end Theseus.Library.IntList
