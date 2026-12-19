import Theseus.Library.Mini.Contract

/-! The named automatic object reserves its destination before evaluating
the plan reference. The caller retains all storage from before reservation.
A successful declaration registers destruction in the enclosing scope. -/
namespace Theseus.Library.Mini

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
def reserved : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}
def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩
def scheduled := Memory.schedule f.named f.site.loc dtorName
def binding : Param := ⟨f.id,ty,false⟩
def stmt (i : Info) (arg : Expr) :=
  Stmt.seq [.decl f.binding (.construct i ctorName [arg])]

end Fresh

structure Created (f : Fresh) (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  runtime : out.constantFloor = none
  size : out.blocks.size = f.bs.size + 6
  retired : out.blocks[f.bs.size+5]? = some none
  other : ∀ j : Nat, j < f.bs.size → out.blocks[j]? = f.bs[j]?

end Theseus.Library.Mini
