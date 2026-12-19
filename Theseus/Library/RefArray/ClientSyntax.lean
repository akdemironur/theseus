import Theseus.Library.RefArray.Publish

/-! Shared caller syntax. The positions, selected type, initializer,
number of calls and final index are caller parameters. -/
namespace Theseus.Library.RefArray.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic

structure Call where
  pos : String
  arg : String

structure Tail where
  calls : List Call
  read : String
  index : String
  j : Nat

def ref (d : Template) (id pos : String) :=
  Expr.var ⟨d.ty,.lvalue,pos⟩ id

def exchange (d : Template) (id : String) (c : Call) :=
  Expr.specialization ⟨.void,.prvalue,c.pos⟩ d.exchangeFn [ref d id c.arg]

def call (d : Template) (id : String) (c : Call) := Stmt.eval (exchange d id c)

def Tail.receiver (t : Tail) (d : Template) (id : String) :=
  Expr.unary ⟨.ptr d.ty,.prvalue,t.read⟩ "&" false
    (.cast ⟨d.ty,.lvalue,t.read⟩ "NoOp" (ref d id t.read))

def Tail.get (t : Tail) (d : Template) (id : String) :=
  Expr.call ⟨d.type,.lvalue,t.read⟩ d.atFn
    [t.receiver d id,.lit ⟨.int,.prvalue,t.index⟩ t.j]

def Tail.project (t : Tail) (e : Expr) : Option String → Expr
  | none => e
  | some field => .member ⟨.int,.lvalue,t.read⟩ e field

def Tail.result (t : Tail) (d : Template) (id : String) (via : Option String) :=
  Stmt.ret (some (.cast ⟨.int,.prvalue,t.read⟩ "LValueToRValue"
    (t.project (t.get d id) via)))

def Tail.statements (t : Tail) (d : Template) (id : String) (via : Option String) :=
  t.calls.map (call d id) ++ [t.result d id via]

def ending : Code := [.jump .ret,.endCall "main" .int]
def leaving : Code := [.jump .ret,.leave,.endCall "main" .int]
def finish : Code := [.leave,.endCall "main" .int]

def Tail.load (t : Tail) : Code := .cast ⟨.int,.prvalue,t.read⟩ "LValueToRValue" :: leaving
def Tail.follow (t : Tail) : Option String → Code
  | none => t.load
  | some field => .field ⟨.int,.lvalue,t.read⟩ field :: t.load

variable {α : Type}

def swapped : List Call → α → List α → α → List α
  | [],x,mid,y => ends x mid y
  | _::calls,x,mid,y => swapped calls y mid x

def Tail.cost (t : Tail) := 9*t.calls.length + 2

def item (d : Template) (id pos varPos : String) :=
  Expr.unary ⟨d.ptr,.prvalue,pos⟩ "&" false (.var ⟨d.type,.lvalue,varPos⟩ id)

structure File where
  lhs : String
  rhs : String
  array : String
  obj : String
  literalX : String
  literalY : String
  bracket : String
  itemPos : Nat → String
  varPos : Nat → String
  init : String
  decay : String
  tail : Tail

def File.items (f : File) (d : Template) (ids : List String) :=
  ids.zipIdx.map (fun (id,n) => item d id (f.itemPos n) (f.varPos n))

def File.localAt (f : File) (bs : Array (Option Block)) (sc : Scope) : Local :=
  ⟨⟨f.array,bs,sc,[{}]⟩,f.obj⟩

def File.script (f : File) (d : Template) (ids : List String) (via : Option String) :=
  Pointers.statement f.array f.bracket d.type (f.items d ids) ::
    Local.declaration d f.obj f.array f.init f.decay :: f.tail.statements d f.obj via

end Theseus.Library.RefArray.Caller
