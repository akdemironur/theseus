import Theseus.Library.Mini.PlanModel
import Theseus.Library.Mini.Syntax

/-! The two controlled failures are separate ordinary C++ methods.
Their source locations, fields and thrown numbers differ. -/
namespace Theseus.Library.Mini
namespace Source

def planCtorName := "_ZN10GrowthPlanC1Ev"
def planCtor : Func := ⟨planCtorName,[receiver planTy],.void,.seq [
  .fieldInit allocations (.unary (info "10:39") "-" false (.lit (info "10:40") 1)),
  .fieldInit copies (.unary (info "10:51") "-" false (.lit (info "10:52") 1)),
  .fieldInit destroyed (.lit (info "10:66") 0),.block []],true⟩

theorem planCtor_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == planCtorName) = some planCtor := link.function rfl

end Source
namespace Charge
open Source

def param : Charge → Param
  | .allocation => allocations
  | .copy => copies

structure Positions where
  test : String
  zero : String
  raise : String
  code : String
  positive : String
  rhs : String
  change : String
  one : String

def pos : Charge → Positions
  | .allocation => ⟨"13:9","13:24","13:27","13:33","14:9","14:23","14:26","14:41"⟩
  | .copy => ⟨"17:9","17:19","17:22","17:28","18:9","18:18","18:21","18:31"⟩

variable (c : Charge)

def test (op lhs rhs : String) :=
  Expr.binary (info lhs .bool) op (load lhs c.param planTy) (.lit (info rhs) 0)

def failure := Stmt.block [.eval (.raise (info c.pos.raise .void)
  (some (.lit (info c.pos.code) c.code)))]

def reduce := Stmt.block [.eval (.binary (info c.pos.change .int .lvalue) "-="
  (field c.pos.change c.param planTy) (.lit (info c.pos.one) 1))]

def check := Stmt.branch (c.test "==" c.pos.test c.pos.zero) c.failure .skip
def spend := Stmt.branch (c.test ">" c.pos.positive c.pos.rhs) c.reduce .skip
def body := Stmt.seq [.block [c.check,c.spend]]
def method : Func := ⟨c.name,[receiver planTy],.void,c.body,false⟩

theorem definition {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == c.name) = some c.method := by
  cases c <;> exact link.function rfl

end Charge
end Theseus.Library.Mini
