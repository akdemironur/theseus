import tests.framework.invoke.Compose
import Theseus.Framework.SelectionMode

/-! Read a counter declaration, a finite sequence of checked calls, a lexical
    pair of owner declarations followed by transfer, and a final observation.
    Parsing proposes parameters. The consumer must still match the entire
    statement, including the receivers, conversions and dispatch names. -/
namespace DerivedPair
open Theseus Theseus.Library Theseus.Logic
open Unique.Caller (allocate null)

structure Shape where
  counter : Accumulator.Client.Plan
  left : String
  right : String
  leftLoc : String
  rightLoc : String
  allocLoc : String
  valueLoc : String
  payload : Int
  nullLoc : String
  transfer : Owner.Client.Test

private def update : Stmt → Except (List String) Accumulator.Client.Check
  | .branch (.unary i "!" false (.call c _ [_])) reject .skip =>
    .ok ⟨true,i.atLoc,c.atLoc,reject⟩
  | .branch (.call c _ [_]) reject .skip => .ok ⟨false,c.atLoc,c.atLoc,reject⟩
  | _ => .error ["expected a guarded update"]

def decode (body : Stmt) : Except (List String) Shape := do
  let .block (.seq [.decl total (.construct ctor _ [.lit arg initial])] :: tail) := body
    | throw ["expected an integer constructor"]
  let .ret (some (.call last _ [_])) :: .block [first,second,send] :: guards := tail.reverse
    | throw ["expected an owner scope before the final observation"]
  let .seq [.decl s (.construct l _ [.newObj a none (some (.lit v z))])] := first
    | throw ["expected an owner of a newly allocated integer"]
  let .seq [.decl d (.construct r _ [.cast n "NullToPointer" (.lit _ 0)])] := second
    | throw ["expected an empty receiver"]
  unless total.id != s.id && total.id != d.id && s.id != d.id do
    throw ["captured local"]
  let .branch (.unary neg "!" false (.call call _ [_,.var t _])) reject .skip := send
    | throw ["expected a guarded transfer"]
  let tests ← guards.reverse.mapM update
  return ⟨⟨total.id,ctor.atLoc,arg.atLoc,initial,tests,last.atLoc⟩,
    s.id,d.id,l.atLoc,r.atLoc,a.atLoc,v.atLoc,z,n.atLoc,
    ⟨true,neg.atLoc,call.atLoc,t.atLoc,reject⟩⟩

namespace Shape
variable (r : Shape)

def first (ctor : String) := Stmt.seq [.decl ⟨r.left,Owner.Client.ty,false⟩
  (.construct ⟨Owner.Client.ty,.prvalue,r.leftLoc⟩ ctor [allocate r.allocLoc r.valueLoc r.payload])]

def second (ctor : String) := Stmt.seq [.decl ⟨r.right,Owner.Client.ty,false⟩
  (.construct ⟨Owner.Client.ty,.prvalue,r.rightLoc⟩ ctor [null r.nullLoc])]

def body (a : Accumulator.Client.Names) (b : Owner.Names) (ctor : String) :=
  Stmt.block (.seq [r.counter.declare a] ::
    (r.counter.tests.map (·.stmt a r.counter.id) ++
      [.block [r.first ctor,r.second ctor,r.transfer.stmt b r.left r.right],
       .ret (some (Accumulator.Client.getCall a r.counter.id r.counter.getLoc))]))

/- Public constructor costs used by this fragment. Each local reserves its
   root and one field and spends two activation slots. Only the first owner
   also allocates a pointee, between root reservation and field publication. -/
-- Keep the additions visible to the existing spatial planner's arithmetic check.
scoped notation "localCost" => (1 + 1 + 2 : Nat)
scoped notation "fullCost" => (localCost + 1)
scoped notation "declarations" => (fullCost + localCost)
def scopeCost : Nat := declarations + 1 + 2

def source (m : Memory) : Unique.Site :=
  ⟨r.left,m.blocks.size,m.blocks.size + 1 + 1⟩
def receiver (m : Memory) : Unique.Site :=
  ⟨r.right,m.blocks.size + fullCost,m.blocks.size + fullCost + 1⟩
def held (m : Memory) : Unique.Holding := some (m.blocks.size + 1,r.payload)

/-- One slot for main and one per checked update, as in Sequence.interleave. -/
def cursor := 1 + localCost + r.counter.tests.length
def slots := r.cursor + scopeCost + 1
def history (b : Owner.Names) : Word :=
  let m := InvokeCases.Region.sample r.cursor
  Owner.Client.disposed b (r.source m) (r.receiver m)

theorem atCursor (b : Owner.Names) {m : Memory} (size : m.blocks.size = r.cursor) :
    Owner.Client.disposed b (r.source m) (r.receiver m) = r.history b := by
  simp only [history,InvokeCases.Region.sample,Owner.Client.disposed,source,receiver,
    Unique.Site.loc,Array.size_replicate,size]

end Shape
end DerivedPair
