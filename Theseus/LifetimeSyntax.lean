import Theseus.LifetimeCommon

namespace Theseus.Lifetime

def info (n : String) : Info := ⟨.record n, .prvalue, n⟩
def ctor (n : String) := "C." ++ n
def dtor (n : String) := "D." ++ n
def make (n : String) := Expr.construct (info n) (ctor n) []
def init (n : String) := Stmt.fieldInit (field n) (make n)
def lastStmt (fail : Bool) := if fail then throwStmt else Stmt.skip

structure Class where
  name : String
  members : List String
  fail : Bool := false
  effect : Effect := {}
  escape : Bool := false
  deriving DecidableEq, Repr

def Class.record (c : Class) : Record :=
  { name := c.name, fields := c.members.map field, dtor := some (dtor c.name) }
def Class.body (c : Class) : Stmt := .seq (c.members.map init ++ [lastStmt c.fail])
def Class.construct (c : Class) := method (ctor c.name) c.name c.body
def Class.destruct (c : Class) := method (dtor c.name) c.name (dbody c.effect c.escape)

def rootVar (n : String) : Param := ⟨"root", .record n, false⟩
def entry (n : String) : Func :=
  ⟨"main", [], .int, .seq [
    .decl ⟨"g",.int,false⟩ (.lit ⟨.int,.prvalue,"0"⟩ 0),
    .attempt (.block [.decl (rootVar n) (make n)]) [(none,.skip)]], false⟩

def program (table : List Class) (n : String) : Program :=
  { funcs := entry n :: helper :: (table.map Class.construct ++ table.map Class.destruct)
    records := table.map Class.record }

end Theseus.Lifetime
