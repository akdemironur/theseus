import Theseus.Library.Search.ClientSyntax
import Theseus.Library.Search.RangeOwnership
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

def receipts (γ : GName) (f : File) (a : Input) :=
  iprop(owner γ (buffer f).blocks.size .auto a.d.elem a.full.length ∗
    tickets γ ((descriptor f a).owned a.d a.request))

theorem inputs (ok : Conditions f a) : Inputs ok.window (ready f a) := by
  let s := descriptor f a
  have lt : (buffer f).blocks.size < s.bs.size := by
    change (buffer f).blocks.size < ((buffer f).blocks.push _).size; simp
  have arr : (ready f a).blocks[(buffer f).blocks.size]? =
      some (some (Site.result a.full a.d.elem)) :=
    (s.prior a.d a.request _ lt).trans ((buffer f).present _)
  have nz : s.bs.size ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt lt)
  have data : Logic.Iter.Live (ready f a) ok.window.owner :=
    ⟨Nat.one_ne_zero,ok.extent.1,⟨_,arr,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  have record : Method.Direct (ready f a) s.loc (s.header a.d .live) a.d.rangeName :=
    ⟨nz,s.headerAt _ _ _ _,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩
  have mem : ∀ u : Field, MemberAt (ready f a) (s.header a.d .live) (u.name a.d) (u.ty a.d)
      (u.value a.request) := fun u =>
    ⟨_,_,_,_,RangeSite.found a.c.rangeLayout s u _,rfl,s.atField a.d a.request u rfl⟩
  exact ⟨data,⟨_,arr,rfl⟩,_,record,rfl,mem .first,mem .last,mem .key⟩

theorem arrayGrant (ok : Conditions f a) :
    heap γ {} ⊢ |==> (heap γ (initialized f a) ∗ owner γ (buffer f).blocks.size .auto
      a.d.elem a.full.length ∗ values γ ok.window 0 a.full) := by
  let s := buffer f
  have nz : s.blocks.size ≠ 0 := Nat.one_ne_zero
  have enter : heap γ {} ⊢ heap γ s.before := heap.transport (fun _ _ h => h) rfl
  have alloc : Allocation (initialized f a) s.blocks.size (Site.result a.full a.d.elem)
      .auto a.d.elem (a.full.map Value.num).length := by
    rw [List.length_map]
    exact Site.typed_allocation nz _
  have slots : ∀ j x, (a.full.map Value.num)[j]? = some x →
      Slot (initialized f a) ⟨s.blocks.size,j⟩ (Site.result a.full a.d.elem)
        0 a.d.elem .live x := by
    intro j x h
    rw [List.getElem?_map] at h
    obtain ⟨z,atIndex,rfl⟩ := Option.map_eq_some_iff.mp h
    exact Site.typed_slot a.d.numeric nz rfl atIndex
  have issue := fresh_region (m := s.before) (γ := γ) (by rfl) alloc slots (s.old _) rfl
  rw [List.length_map] at issue
  exact enter.trans issue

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
  imod arrayGrant ok $$ W with ⟨W,O,X⟩
  have fresh := RangeSite.grant (d := a.d) (r := a.request) (γ := γ) nz rfl
  change iprop(heap γ (initialized f a) ⊢ |==> (heap γ (ready f a) ∗
    tickets γ ((descriptor f a).owned a.d a.request))) at fresh
  imod fresh $$ W with ⟨W,Y⟩
  imodintro
  unfold finish receipts at next
  iapply next γ $$ [$W $X $O $Y]

end Theseus.Applications.SeekClient
