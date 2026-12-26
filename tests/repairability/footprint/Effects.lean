import Theseus.Repairability.Inhabited
import Theseus.Repairability.Footprint

open Theseus Theseus.Repairability

private def prim : Info := ⟨.int,.prvalue,"return"⟩
private def ptr : Info := ⟨.ptr .int,.prvalue,"pointer"⟩
private def slot (arg : String) : Expr :=
  .unary ⟨.int,.lvalue,"*"⟩ "*" false
    (.cast ptr "LValueToRValue" (.var {ptr with cat := .lvalue} arg))

-- int store(int *a, int *b) { *a = 11; return *b; }
private def store : Func :=
  { name := "store", result := .int,
    params := [⟨"a",.ptr .int,false⟩,⟨"b",.ptr .int,false⟩],
    body := .block [.eval (.binary prim "=" (slot "a") (.lit prim 11)),
      .ret (some (.cast prim "LValueToRValue" (slot "b")))] }

private def p : Program := { funcs := [store] }
private def mem : Memory :=
  { blocks := #[none, some {storage := .dynamic true, ty := some .int, size := 2, fill := .num 4, cells := ∅}] }
private def start (k : Code) (j : Nat := 0) : State :=
  .live (.invoke prim "store" [0,1] :: k) [.ptr ⟨1,j⟩,.ptr ⟨1,0⟩] mem
private def fp : Footprint :=
  { regions := [{arg := 0,write := true}, {arg := 1}] }
private def view := fp.lens ["store"]
private def response (_ : Key) : Act := (11,[11])

set_option maxRecDepth 10000

-- One private parameter block per argument expires. The caller sees the
-- new value through the second alias, and its unrelated cell is untouched.
example : Admissible p [(start [],11)] view (fun a => a = (11,[11])) :=
  inhabited_sound (arity := 2) (fuel := 64) (policy := response)
    (fun _ => rfl) (by decide +kernel)

-- Independently check the real body for all orders, including orders
-- that were not needed for the common response above.
example : Interface.verify p [⟨start [],11⟩] 2 64 = true := by decide +kernel

-- A different offset changes the actual read. Omitting the write in an
-- effect proposal or pretending it was a read-only call also fails.
example : inhabited p [(start [] 1,4)] view response 2 64 = false := by decide +kernel
example : inhabited p [(start [],11)] view (fun _ => (11,[4])) 2 64 = false := by decide +kernel
example : inhabited p [(start [],11)] (({} : Footprint).lens ["store"])
    (fun _ => (11,[])) 2 64 = false := by decide +kernel

-- This continuation can distinguish the two private tombstones by
-- converting the next allocated pointer to an integer. Equal live cells
-- are insufficient evidence for the normalization premise.
private def observesSize : Code :=
  [.drop, .eval (.cast ⟨.ulong,.prvalue,"token"⟩ "PointerToIntegral"
    (.newObj ptr none none))]
example : Interface.closes p 2 (4 * 2^32) 64 (start observesSize) = true := by decide +kernel
example : (view (start observesSize) |>.bind fun x => x.2 (11,[11]) |>.map
    (Interface.closes p 2 (2 * 2^32) 64)) = some true := by decide +kernel
example : inhabited p [(start observesSize,0)] view response 2 64 = false := by decide +kernel

#print axioms Theseus.Repairability.inhabited_sound
