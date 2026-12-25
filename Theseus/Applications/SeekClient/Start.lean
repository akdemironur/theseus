import Theseus.Library.Search.ClientStorage
import Theseus.Framework.ResultGuard

/-! Allocate and initialize the independent caller's automatic array
and public search arguments. Materialize both sets of permissions. -/
noncomputable section
namespace Theseus.Applications.SeekClient
open Library Library.Search Library.Search.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {γ : GName} {a : Input} {f : File}

structure Probe where
  guard : Framework.ResultGuard
  mode : Mode
  call : String
  data : String
  range : String

def Probe.frame (x : Probe) (f : File) : File :=
  {f with call := x.call, data := x.data, range := x.range}

def Probe.query (x : Probe) (a : Input) : Input := {a with mode := x.mode}

def Probe.inspect (x : Probe) (f : File) (a : Input) :=
  x.guard.statement (Caller.call (x.frame f) (x.query a))

def observation (a : Input) : Option Probe → Int
  | none => a.answer
  | some x => if a.answer = 0 then 0 else x.guard.answer

def tail (f : File) (a : Input) : Option Probe → List Stmt
  | none => [returnStmt f a]
  | some x => [x.inspect f a,returnStmt f a]

def body (f : File) (a : Input) (probe : Option Probe) :=
  arrayStmt f a :: rangeStmt f a :: tail f a probe

structure Starts (p : Program) (f : File) (a : Input) (probe : Option Probe) : Prop where
  record : p.records.find? (·.name == a.d.rangeName) = some (Source.rangeRecord a.d)
  main : initial p = .live [.exec (.block (body f a probe)),.endCall "main" .int] [] {}

def finish (z : Int) := results (· = z) (fun _ => False)
def pending (f : File) (a : Input) (probe : Option Probe) : Code :=
  (tail f a probe).map Instr.exec ++ [.leave,.endCall "main" .int]
def returnCode (f : File) (a : Input) := pending f a none

theorem start {probe : Option Probe} {z : Int} (entry : Starts p f a probe) (ok : Conditions f a)
    (next : ∀ γ, iprop(heap γ (ready f a) ∗ values γ ok.window 0 a.full ∗ receipts γ f a ⊢
      wp p (.live (pending f a probe) [] (ready f a)) [] (finish z))) :
    VerifiedMain p (· = z) (fun _ => False) := by
  intro γ
  rw [entry.main]
  apply To.wp Arguments.block
  have array : Exec p (arrayStmt f a) (buffer f).before (initialized f a) :=
    Site.typed_execute (s := buffer f) a.d.numeric Nat.one_ne_zero (by change 1 < 2^31; decide)
      ok.extent.2.1 ok.extent.1 (fun z h => literal_num (ok.fits z (.tail _ h)))
  have nz : (descriptor f a).bs.size ≠ 0 := by
    change ((buffer f).blocks.push _).size ≠ 0; simp
  have range : Exec p (rangeStmt f a) (initialized f a) (ready f a) :=
    RangeSite.declare entry.record a.c.rangeLayout nz (by change 2 + 4 ≤ 2^31; decide) rfl
      (by have := ok.extent; omega) (by have := ok.extent; omega) ok.value
  apply To.wp (array (.exec (rangeStmt f a) :: pending f a probe) [])
  apply To.wp (range (pending f a probe) [])
  refine BIBase.Entails.trans of_scalar (BIBase.Entails.trans ?_ wp_update)
  iintro W
  imod ok.array $$ W with ⟨W,O,X⟩
  have fresh := RangeSite.grant (d := a.d) (r := a.request) (γ := γ) nz rfl
  change iprop(heap γ (initialized f a) ⊢ |==> (heap γ (ready f a) ∗
    tickets γ ((descriptor f a).owned a.d a.request))) at fresh
  imod fresh $$ W with ⟨W,Y⟩
  imodintro
  unfold finish receipts at next
  iapply next γ $$ [$W $X $O $Y]

end Theseus.Applications.SeekClient
