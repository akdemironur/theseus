import Theseus.Library.Ring.IteratorSyntax
import Theseus.Library.Ring.Caller

/-! Public expression shapes of the weighted client's traversal. -/
namespace Theseus.Library.Ring.Client

def accumulate (dest weight op atVar : String) : Stmt :=
  let left := Expr.cast ⟨.int,.prvalue,weight⟩ "LValueToRValue" (var weight "d19" .int)
  .eval (.binary ⟨.int,.lvalue,dest⟩ "+=" (var dest "d20" .int)
    (.binary ⟨.int,.prvalue,weight⟩ "*" left (iterRead op atVar "d21")))

def traversal (file : String) : Stmt :=
  let atRow := loc file
  .block [IteratorResult.declaration "d21" (atRow 9 18) "d17",
    .loop (iterTest (atRow 9 35) (atRow 9 38) (atRow 9 41) "d21" "d17")
      (.block [accumulate (atRow 10 5) (atRow 10 15) (atRow 10 24) (atRow 10 25),
        .eval (.unary ⟨.int,.lvalue,atRow 11 5⟩ "++" false (var (atRow 11 7) "d19" .int))])
      (iterAdvance (atRow 9 56) (atRow 9 58) "d21") true]

end Theseus.Library.Ring.Client
