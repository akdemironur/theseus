import Theseus.Library.Queue.Public

/-! Public inputs to an automatic queue declaration. Constructor
arguments are evaluated after reservation of the named destination. -/
namespace Theseus.Library.Queue

structure Fresh where
  bs : Array (Option Block)
  id : String
  sc : Scope
  rest : List Scope
  base : Addr

namespace Fresh
variable (f : Fresh)

def before : Memory := ⟨f.bs,f.sc :: f.rest⟩
def site : Site := ⟨f.id,f.bs.size,f.base⟩
def named : Scope :=
  {f.sc with names := (f.id,f.site.loc) :: f.sc.names, owned := f.bs.size :: f.sc.owned}

def reserved : Block :=
  {storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some f.id}

def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩

def scheduled := Memory.schedule f.named f.site.loc ""

def binding : Param := ⟨f.id,ty,false⟩
def stmt (i : Info) (e cap : Expr) : Stmt :=
  .seq [.decl f.binding (.construct i ctorName [e,cap])]

end Fresh
end Theseus.Library.Queue
