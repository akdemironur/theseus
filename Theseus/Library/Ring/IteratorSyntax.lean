import Theseus.Library.Ring.IteratorCreation

namespace Theseus.Library.Ring.Client

def iterAddress (op atVar id : String) (readonly : Bool) : Expr :=
  let ty := Ty.record iteratorName
  let obj := var atVar id ty
  .unary ⟨.ptr ty,.prvalue,op⟩ "&" false
    (if readonly then .cast ⟨ty,.lvalue,atVar⟩ "NoOp" obj else obj)

def iterTest (left op right id parent : String) : Expr :=
  let i : Info := ⟨.bool,.prvalue,left⟩
  .cleanup i (.call i unequalName [iterAddress op left id true,
    IteratorResult.temporary (.past true) right (self right parent false)])

def iterRead (op atVar id : String) : Expr :=
  .cast ⟨.int,.prvalue,op⟩ "LValueToRValue" (.call ⟨.int,.lvalue,op⟩ derefName
    [iterAddress op atVar id true])

def iterAdvance (op atVar id : String) : Stmt :=
  .eval (.call ⟨.record iteratorName,.lvalue,op⟩ Direction.forward.name
    [iterAddress op atVar id false])

end Theseus.Library.Ring.Client
