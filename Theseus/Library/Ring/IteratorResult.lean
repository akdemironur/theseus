import Theseus.Library.Ring.IteratorContract

/-! Locations of iterator results in the caller. A named begin reserves
its object before the callee receiver. A temporary begin or end allocates
in the return expression after the receiver and any size query. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

def beginName := "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE5beginEv"
def endName := "_ZN6nonstd14ring_span_lite9ring_spanIiNS0_14default_popperIiEELb0EE3endEv"

inductive Destination
  | named (id : String)
  | first
  | past (qualified : Bool)

namespace Destination

def name : Destination → String
  | .past _ => endName
  | _ => beginName

def index (len : Nat) : Destination → Nat
  | .past _ => len
  | _ => 0

def cost : Destination → Nat
  | .past _ => 8
  | _ => 7

def binding (id : String) : Param := ⟨id,.record iteratorName,false⟩

end Destination

structure IteratorResult where
  bs : Object.StorageMap
  rest : List Scope
  dest : Destination

namespace IteratorResult

variable (f : IteratorResult)

def before : Memory := ⟨f.bs, f.rest⟩

def root : Nat := f.bs.size + match f.dest with
  | .named _ => 0
  | .first => 1
  | .past _ => 2

def start : Nat := f.bs.size + match f.dest with
  | .past _ => 3
  | _ => 2

def site : IteratorSite := ⟨⟨f.root,0⟩,⟨f.start,0⟩,⟨f.start+1,0⟩,0,0⟩

def owns (j : Nat) : Prop := j = f.root ∨ j = f.start ∨ j = f.start+1

def caller : Scope :=
  match f.dest with
  | .named id => {names := [(id,f.site.loc)]}
  | _ => {}

def scheduled : Scope :=
  {f.caller with owned := [f.root],exits := [("",.loc f.site.loc)]}

def destination (i : Info) (k : Code) : Code :=
  match f.dest with
  | .named id => .initLocal i (Destination.binding id) f.site.loc :: k
  | .past true => .cast ⟨.record iteratorName,.prvalue,i.atLoc⟩ "NoOp" ::
    .cast i "MaterializeTemporaryExpr" :: k
  | _ => .cast i "MaterializeTemporaryExpr" :: k

structure Constructed (out : Memory) : Prop where
  scopes : out.scopes = f.scheduled :: f.rest
  size : out.blocks.size = f.bs.size + f.dest.cost
  prior : ∀ j, j < f.bs.size → out.blocks[j]? = f.bs[j]?
  other : ∀ j, f.bs.size ≤ j → j < out.blocks.size → ¬ f.owns j → out.blocks[j]? = some none

end IteratorResult
end Theseus.Library.Ring
