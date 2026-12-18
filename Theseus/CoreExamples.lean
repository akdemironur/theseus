import Theseus.CoreGround
import Theseus.CoreValidator
import Theseus.RepairSyntax

/-! Exercise the proof-producing interface, including direct local
placement. Keep failures of the type/effect pass distinct from
violations discovered by instruction verification. -/
namespace Theseus.CoreLife.Examples
open Validator Repair

def localX : Param := ⟨"x",ty,false⟩
def endX := Stmt.eval (.endClass voidInfo "x" "X")
def replaceX := Stmt.eval (.placeClass ptr "x" "X" init)

def main (stmts : List Stmt) : Func := ⟨"main",[],.int,.block stmts,false⟩
def withBody (stmts : List Stmt) : Program :=
  {program [] with funcs := main stmts :: (program []).funcs.tail}

def direct := withBody [.decl localX init,endX,replaceX]

set_option maxHeartbeats 10000000
set_option maxRecDepth 32768

theorem direct_accepted : Accepted direct := by validate_lifetime

def i : Param := ⟨"i",.int,false⟩
def readI := Expr.cast num "LValueToRValue" (.var {num with cat := .lvalue} "i")
def inc := Expr.unary num "++" true (.var {num with cat := .lvalue} "i")

def forked : Program :=
  let ctor : Func := ⟨"both",[receiver "X",⟨"a",.int,false⟩,⟨"b",.int,false⟩],.void,.skip,false⟩
  let p := withBody [.decl i (.lit num 1),.decl localX (.construct obj "both" [inc,inc]),
    .ret (some readI)]
  {p with funcs := ctor :: p.funcs}

theorem forked_accepted : Accepted forked := by
  validate_lifetime
  lifetime_fork
  all_goals lifetime_block

def field : Param := ⟨"tag",.int,false⟩
def tagged (during : List Stmt) : Program :=
  let ctor : Func := ⟨"tagged",[receiver "X"],.void,.fieldInit field (.lit num 4),false⟩
  let make := Expr.construct obj "tagged" []
  let p := withBody ([.decl localX make,endX] ++ during ++ [.eval (.placeClass ptr "x" "X" make)])
  {p with funcs := ctor :: p.funcs,
          records := [{name := "X",fields := [field],dtor := some "~X"}]}

def stale := tagged [.eval (.cast num "LValueToRValue"
  (.member {num with cat := .lvalue} (.var {obj with cat := .lvalue} "x") "tag"))]

def subobject : Program :=
  let inner : Param := ⟨"inner",ty,false⟩
  let box := Ty.record "Box"
  let ctor : Func := ⟨"makeBox",[receiver "Box"],.void,.fieldInit inner init,false⟩
  let dtor : Func := ⟨"dropBox",[receiver "Box"],.void,.skip,true⟩
  let p := withBody [
    .decl ⟨"box",box,false⟩ (.construct ⟨box,.prvalue,""⟩ "makeBox" []),
    .decl ⟨"alias",ty,true⟩ (.member {obj with cat := .lvalue} (.var ⟨box,.lvalue,""⟩ "box") "inner"),
    .eval (.endClass voidInfo "alias" "X"),
    .eval (.placeClass ptr "alias" "X" init)]
  {p with funcs := ctor :: dtor :: p.funcs,
          records := {name := "Box",fields := [inner],dtor := some "dropBox"} :: p.records}

def overflow := withBody [.decl i (.lit num 2147483647),.eval inc]
def missing := withBody [.decl localX init,endX]
def wrongType := withBody [.decl localX init,endX,.eval (.placeClass ptr "x" "Y" init)]
def unresolved := withBody [.decl localX init,endX,.eval (.placeClass ptr "y" "X" init)]
def doubled := withBody [.decl localX init,.decl localX init]
def duplicateField : Program :=
  let field : Param := ⟨"f",.int,false⟩
  {direct with records := [{name := "X",fields := [field,field],dtor := some "~X"}]}
def effect := withBody [.decl i (.lit num 1), .eval
  (.binary num "+=" (.var {num with cat := .lvalue} "i") (.lit num 2))]

theorem rejected : ∀ p ∈ [stale,missing,wrongType,unresolved,doubled,duplicateField,effect],
    ¬Accepted p := by
  have screenFail : [stale,missing,wrongType,unresolved,doubled,duplicateField,effect].all
      (fun p => !screen p) = true := by decide +kernel
  intro p mem
  apply rejection
  simpa using List.all_eq_true.mp screenFail p mem

private theorem witness {p : Program} {f : Fault}
    (runBad : run p 200 (initial p) = some (.fault f)) :
    OutcomeOf p (.fault f) ∧ ¬Accepted p := by
  refine ⟨initial_sound runBad, fun a => ?_⟩
  obtain ⟨_,path,fin⟩ := initial_sound runBad
  cases fin
  exact a.no_fault f path

theorem gap_access :
    Accepted (tagged []) ∧ OutcomeOf stale (.fault (.ub "i: object outside its lifetime")) ∧
    ¬Accepted stale := by
  refine ⟨⟨by decide +kernel, ground_sound (n := 200) (by decide +kernel)⟩, witness ?_⟩
  lifetime_eq

theorem member_target :
    screen subobject = true ∧ OutcomeOf subobject
      (.fault (.unsupported "throw: expected a complete automatic class object")) ∧
    ¬Accepted subobject := by
  exact ⟨by decide +kernel, witness (by lifetime_eq)⟩

theorem arithmetic :
    screen overflow = true ∧ OutcomeOf overflow (.fault (.ub "i: signed integer overflow")) ∧
    ¬Accepted overflow := by
  exact ⟨by decide +kernel, witness (by lifetime_eq)⟩

end Theseus.CoreLife.Examples
