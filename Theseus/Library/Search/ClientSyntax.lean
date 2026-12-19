import Theseus.Library.Search.RangeInit
import Theseus.Library.Search.Contract
import Theseus.Logic.ArrayOwnership

/-! Source parameters of an independent caller. Declaration names,
locations, element type and capacity, key, interval, values on both
sides and choice of iterator are all caller inputs. -/
namespace Theseus.Library.Search.Caller
open Logic Logic.Indexed

structure File where
  dataId : String
  rangeId : String
  array : String
  item : Nat → String
  fields : Locations
  conversion : String
  call : String
  data : String
  range : String

structure Input where
  c : Selection
  mode : Mode
  left : List Int
  xs : List Int
  right : List Int
  key : Int

namespace Input
variable (a : Input)

abbrev d := a.c.template
def full := a.left ++ a.xs ++ a.right
def request : Request := ⟨a.left.length,a.left.length+a.xs.length,a.key⟩
def answer := a.left.length + seek a.key a.xs

theorem capacity : a.d.capacity = 2 ∨ a.d.capacity = 4 := by
  unfold d; cases a.c <;> decide

end Input

variable (f : File) (a : Input)

structure Conditions : Prop where
  names : f.dataId ≠ f.rangeId
  length : a.full.length = a.d.capacity
  fits : ∀ z ∈ a.key :: a.full, a.d.kind.fits z

def dataArg := Expr.var ⟨a.d.array,.lvalue,f.data⟩ f.dataId

def rangeArg :=
  let i := Info.mk a.d.rangeTy .lvalue f.range
  Expr.cast i "NoOp" (.var i f.rangeId)

def call := Expr.specialization ⟨.uint,.prvalue,f.call⟩ (a.d.fn a.mode)
  [dataArg f a,rangeArg f a]

def returnStmt :=
  Stmt.ret (some (.cast ⟨.int,.prvalue,f.conversion⟩ "NoOp"
    (.cast ⟨.int,.prvalue,f.call⟩ "IntegralCast" (call f a))))

def arrayStmt := Automatic.Site.statement f.dataId f.array f.item a.full a.d.elem
def rangeStmt := rangeDecl a.d f.rangeId a.request f.fields

structure Entry (p : Program) : Prop where
  record : p.records.find? (·.name == a.d.rangeName) = some (Source.rangeRecord a.d)
  main : initial p = .live [.exec (.block [arrayStmt f a,rangeStmt f a,returnStmt f a]),
    .endCall "main" .int] [] {}

def buffer : Automatic.Site :=
  ⟨f.dataId,(default : Memory).blocks,{},[{}]⟩

def initialized := (buffer f).after a.full a.d.elem
def descriptor : RangeSite :=
  ⟨(initialized f a).blocks,
    {names := [(f.dataId,(buffer f).addr)], owned := [(buffer f).blocks.size]},[{}],f.rangeId⟩

def ready := (descriptor f a).after a.d a.request

variable {f a} {p : Program}

theorem Conditions.value (ok : Conditions f a) : a.d.kind.fits a.key :=
  ok.fits a.key (List.mem_cons_self ..)

theorem Conditions.extent (ok : Conditions f a) :
    0 < a.full.length ∧ a.full.length < 2^32 ∧ a.request.first ≤ a.request.last ∧
      a.request.last ≤ a.full.length := by
  have := a.capacity
  have len := ok.length
  simp only [Input.full,Input.request,List.length_append] at len ⊢
  omega

def Conditions.window (ok : Conditions f a) : Window a.d :=
  ⟨⟨(buffer f).blocks.size,0,a.d.elem,a.full.length⟩,(descriptor f a).loc,
    a.request.first,a.request.last,a.key,rfl,ok.length,
    by rw [← ok.length]; exact ok.extent.2.1,ok.extent.2.2,ok.value⟩

theorem Conditions.room (ok : Conditions f a) :
    (ready f a).blocks.size + a.mode.room a.xs.length ≤ 2^31 := by
  have sz : (ready f a).blocks.size = (descriptor f a).bs.size + 4 := RangeSite.size _ _ _
  have len := ok.length
  have := a.capacity
  simp only [Input.full,List.length_append] at len
  rw [sz,show (descriptor f a).bs.size = (buffer f).blocks.size + 1 from Array.size_push _,
    show (buffer f).blocks.size = 1 from rfl]
  cases a.mode <;> simp [Mode.room,Mode.width,Mode.extra]
  omega

theorem Conditions.answer (ok : Conditions f a) : Fits a.answer := by
  have bound := (seek_first a.key a.xs).bound
  have := a.capacity
  have len := ok.length
  simp only [Input.full,List.length_append] at len
  unfold Fits Input.answer
  omega

end Theseus.Library.Search.Caller
