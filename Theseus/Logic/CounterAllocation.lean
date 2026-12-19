import Theseus.Logic.CounterModel
import Theseus.Logic.GuardLocal

/-! Fresh automatic Counter construction. A reserved root and its
member, followed by the two by-value parameters, need four free slots.
The provisional allocation is never treated as an initialized cell. -/
noncomputable section
namespace Theseus.Logic.Counter
open Object Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Fresh where
  bs : StorageMap
  id : String
  s : Scope
  rest : List Scope
  nz : bs.size ≠ 0
  room : bs.size + 4 ≤ 2^31
  runtime : Runtime (s :: rest)

namespace Fresh
variable (f : Fresh) (n : Int)

def before : Memory := ⟨f.bs,f.s :: f.rest⟩
def root := addr f.bs.size
def field := addr (f.bs.size + 1)
def self := addr (f.bs.size + 2)
def param := addr (f.bs.size + 3)
def binding := Param.mk f.id ty false
def named : Scope :=
  { f.s with names := (f.id,f.root) :: f.s.names, owned := f.bs.size :: f.s.owned }

def reserved : Block :=
  { storage := .auto, size := 1, ty := some ty, fill := .uninit, cells := ∅
    phase := .reserved, localDecl := some f.id }

def destination : Memory := ⟨f.bs.push (some f.reserved),f.named :: f.rest⟩

def header := owner f.id (f.bs.size+1) 0
def building := {f.header with phase := .constructing}

def uninit : Block :=
  { storage := .member, size := 1, ty := some .int, fill := .uninit, cells := ∅
    phase := .reserved, position := some (f.bs.size,0) }

def started : Memory := ⟨(f.bs.push (some f.building)).push (some f.uninit),f.named :: f.rest⟩

def receiver : Block :=
  { storage := .auto, ty := some (.ptr ty), size := 1, fill := .uninit
    cells := (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.ptr f.root) }

def arg : Block :=
  { storage := .auto, ty := some .int, size := 1, fill := .uninit
    cells := (∅ : _root_.Std.TreeMap Nat Value).insert 0 (.num n) }

def frame : Scope :=
  { names := [("d0",f.param),("this",f.self)], owned := [f.param.block,f.self.block] }

def inside (value : Block) : Memory :=
  ⟨(((f.bs.push (some f.building)).push (some value)).push (some f.receiver)).push (some (arg n)),
    f.frame :: f.named :: f.rest⟩

def allocated (root : Block) : StorageMap :=
  (((f.bs.push (some root)).push (some (member f.bs.size 0 n))).push none).push none

def site : Site where
  bs := f.allocated 0 f.header
  id := f.id
  root := f.bs.size
  value := f.bs.size + 1
  gen := 0
  accessible := by
    refine ⟨f.header,?_,Nat.zero_lt_one,rfl,rfl⟩
    simp only [allocated,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  bound := by simp [allocated]
  valid := f.nz
  nonnull := by omega
  apart := by omega

def scheduled := Memory.schedule f.named f.root ""

def after : Memory := ⟨f.allocated n f.header,f.scheduled :: f.rest⟩

def stmt (i : Info) (e : Expr) :=
  Stmt.seq [.decl f.binding (.construct i ctor [e])]

end Fresh

def CtorSpec :=
  ∀ γ (f : Fresh) n i e, Fits n → i.ty = ty →
    Eval counter e f.destination (.num n) f.destination →
    StmtWP γ counter (f.stmt i e) f.before iprop(True)
      (fun exit out w => iprop(⌜exit = .fall ∧ out = f.after n ∧ w = []⌝ ∗
        CounterRep γ f.site n))

end Theseus.Logic.Counter
