import Theseus.Library.Ring.PopEntry
import Theseus.Logic.SliceDistance

/-! The selected pointer-pair constructor. The third parameter is
the by-value default popper. Its member is a separate subobject,
even though Clang places it at the data pointer's byte offset. -/
namespace Theseus.Library.Ring.Source
open Logic Logic.Indexed

def dataField : Param := ⟨dataId,.ptr .int,false⟩
def usedField : Param := ⟨sizeId,.ulong,false⟩
def limitField : Param := ⟨capacityId,.ulong,false⟩
def frontField : Param := ⟨headId,.ulong,false⟩
def popperField : Param := ⟨popperId,.record popperName,false⟩

def ringRecord : Record :=
  ⟨ringName,[dataField,usedField,limitField,frontField,popperField],none,[],false,[]⟩

def popperRecord : Record := ⟨popperName,[],none,[],false,[]⟩

def initData : Expr :=
  .unary (info "511:20" (.ptr .int)) "&" false
    (.unary (info "511:21" .int .lvalue) "*" false (readVar "511:23" "d6" (.ptr .int)))

def initZero (site : String) : Expr :=
  .cast (info site .ulong) "IntegralCast" (.lit (info site .int) 0)

def initLimit : Expr :=
  .cast (info "513:20" .ulong) "NoOp"
    (.cast (info "513:44" .ulong) "IntegralCast"
      (.binary (info "513:44" .long) "-" (readVar "513:44" "d7" (.ptr .int))
        (readVar "513:50" "d6" (.ptr .int))))

def movePopper : Expr :=
  .cast (info "515:20" (.record popperName) .xvalue) "NoOp"
    (.var (info "515:33" (.record popperName) .lvalue) "d8")

def initPopper : Expr := .construct (info "515:7" (.record popperName)) "" [movePopper]

def powerName := "_ZN6nonstd14ring_span_lite6detail13is_power_of_2ImEEbT_"

def testPower : Expr :=
  let i := info "519:9" .bool
  .cast i "NoOp" (.binary i "||" (.unary i "!" false (.lit i 0))
    (.specialization i powerName [read "519:9" capacityId]))

def assertPower : Stmt :=
  .eval (.cond (info "519:9" .void) testPower (skipAssert "519:9") (failAssert "519:9"))

def ctorParams : List Param :=
  [⟨"this",.ptr (.record ringName),false⟩,⟨"d6",.ptr .int,false⟩,⟨"d7",.ptr .int,false⟩,
   ⟨"d8",.record popperName,false⟩]

def ctorBody : Stmt :=
  .seq [.fieldInit dataField initData,.fieldInit usedField (initZero "512:20"),
    .fieldInit limitField initLimit,.fieldInit frontField (initZero "514:20"),
    .fieldInit popperField initPopper,.block [assertPower]]

def ctor : Func := ⟨ctorName,ctorParams,.void,ctorBody,true⟩

section
variable {p : Program} (link : Header.Linked library p)
include link

theorem ring_def : p.records.find? (·.name == ringName) = some ringRecord := link.record rfl
theorem popper_def : p.records.find? (·.name == popperName) = some popperRecord := link.record rfl
theorem ctor_def : p.funcs.find? (·.name == ctorName) = some ctor := link.function rfl

set_option maxRecDepth 5000 in
theorem ctor_layout : Memory.layout p.records (p.records.length+1) ringRecord.fields =
    .ok ⟨32,8,[(0,8),(8,8),(16,8),(24,8),(0,0)]⟩ := by
  obtain ⟨tail,eq⟩ := List.prefix_iff_eq_take.mpr link.records
  rw [← eq,List.length_append,Nat.add_comm library.records.length]
  rfl'

end

variable {p : Program} {m : Memory} {a : Addr} {n : Nat}

theorem data_eval (r : Range m a n) (direct : Range.direct m a) (pos : 0 < n)
    (start : Eval p (readVar "511:23" "d6" (.ptr .int)) m (.ptr a) m) :
    Eval p initData m (.ptr a) m :=
  Eval.address_deref r direct pos start

theorem limit_eval (r : Range m a n) (bound : n ≤ 2^32)
    (start : Eval p (readVar "513:50" "d6" (.ptr .int)) m (.ptr a) m)
    (stop : Eval p (readVar "513:44" "d7" (.ptr .int)) m (.ptr (advance a n)) m) :
    Eval p initLimit m (.num n) m := by
  have ok : castValue m .ulong "IntegralCast" (.num n) = .ok (.num n) := by
    change (Except.ok (.num ((n : Int) % (2^64 : Int))) : Checked Value) = _
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  exact Eval.cast (Eval.cast (Eval.distance r (by omega) rfl (fun _ _ => rfl)
    stop start) (by decide) ok) (by decide) rfl

theorem zero_eval (site : String) : Eval p (initZero site) m (.num 0) m :=
  Eval.cast Eval.lit (by decide) (by rfl')

/-- The selected Boolean template argument is false. The left operand
of || evaluates to true and short-circuits the trait helper, including
for a runtime capacity that happens to be a power of two. -/
theorem assert_power : Exec p assertPower m m := by
  intro k vs
  let site := "519:9"
  let i := info site .bool
  let good := skipAssert site
  let bad := failAssert site
  let test := Instr.choose (info site .void) [.eval good] [.eval bad]
  let rhs := Expr.specialization i powerName [read site capacityId]
  let lhs := Expr.unary i "!" false (.lit i 0)
  let select := Instr.choose i [.push (.num 1)] [.eval rhs]
  let tail := Instr.cast i "NoOp" :: test :: .drop :: k
  refine To.step (u := .live (.eval (.cond (info site .void) testPower good bad) ::
    .drop :: k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval testPower :: test :: .drop :: k) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval (.binary i "||" lhs rhs) :: tail) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval lhs :: select :: tail) vs m) rfl rfl ?_
  refine To.step (u := .live (.eval (.lit i 0) :: .unary i "!" false :: select :: tail) vs m)
    rfl rfl ?_
  refine To.step (u := .live (.unary i "!" false :: select :: tail) (literal i 0 :: vs) m)
    rfl rfl ?_
  refine To.step (u := .live (select :: tail) (boolean true :: vs) m) rfl rfl ?_
  refine (To.choose (b := true) rfl).trans ?_
  refine To.step (u := .live tail (.num 1 :: vs) m) rfl rfl ?_
  refine To.step (u := .live (test :: .drop :: k) (.num 1 :: vs) m) rfl rfl ?_
  refine (To.choose (b := true) rfl).trans ?_
  exact (Eval.cast Eval.lit (by decide) rfl _ _).trans (Segment.one rfl rfl)

end Theseus.Library.Ring.Source
