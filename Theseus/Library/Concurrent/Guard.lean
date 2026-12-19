import Theseus.Syntax

/-! Exact guard declarations and their external mutex ABI. The scope
compiler accepts one empty class with precisely these bodies. Neither
primitive has a local implementation inside a linked program. -/
namespace Theseus.Library.Concurrent.Guard

abbrev Loc := Nat → Nat → String

def ctorName := "_ZN5GuardC1Ev"
def dtorName := "_ZN5GuardD1Ev"
def lockName := "_Z10lock_mutexv"
def unlockName := "_Z12unlock_mutexv"
def ty := Ty.record "Guard"

def record : Record := {name := "Guard",fields := [],dtor := some dtorName}

def ctor (loc : Loc) : Func :=
  ⟨ctorName,[⟨"this",.ptr ty,false⟩],.void,
    .seq [.block [.eval (.call ⟨.void,.prvalue,loc 7 13⟩ lockName [])]],false⟩

def dtor (loc : Loc) : Func :=
  ⟨dtorName,[⟨"this",.ptr ty,false⟩],.void,
    .seq [.block [.eval (.call ⟨.void,.prvalue,loc 8 14⟩ unlockName [])]],true⟩

def decl (id : String) (pos : String) : Stmt :=
  .seq [.decl ⟨id,ty,false⟩ (.construct ⟨ty,.prvalue,pos⟩ ctorName [])]

structure Link (p : Program) (loc : Loc) : Prop where
  ctor : p.funcs.find? (·.name == ctorName) = some (Guard.ctor loc)
  dtor : p.funcs.find? (·.name == dtorName) = some (Guard.dtor loc)
  record : p.records.find? (·.name == "Guard") = some Guard.record
  lock : p.funcs.find? (·.name == lockName) = none
  unlock : p.funcs.find? (·.name == unlockName) = none

end Theseus.Library.Concurrent.Guard
