import Theseus.Library.Mini.LocalAPI
import Theseus.Library.Mini.CounterAPI

/-! Source parameters for clients which catch two failed growth attempts,
keep a reference across both handlers and then reuse the same vector.
The embedded statements are checked separately against each import. -/
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed

structure File where
  plan : String
  vector : String
  lhs : String
  rhs : String
  keep : String
  copyCode : String
  moveCode : String
  pos : Nat → Nat → String
  argX : String
  argY : String

structure Input where
  x : Int
  y : Int
  useRight : Bool
  copies : Nat
  placeholders : Nat
  request : Nat
  capacity : Nat
  noOps : List Nat

def Input.index (a : Input) : Nat := if a.useRight then 1 else 0
def Input.last (a : Input) := if a.useRight then a.y else a.x
def Input.answer (a : Input) := a.x + 2*a.y + a.last
def Input.afterCopy (a : Input) : Int := 1 + (a.copies : Int)
def Input.afterMove (a : Input) : Int := a.afterCopy + (a.placeholders : Int)

structure Valid (g : File) (a : Input) : Prop where
  distinct : [g.plan,g.vector,g.lhs,g.rhs,g.keep,g.copyCode,g.moveCode].Nodup
  fits : Fits a.x ∧ Fits a.y ∧ Fits (2*a.y) ∧ Fits (a.x+2*a.y) ∧ Fits a.answer
  prefixSize : a.copies < 2 ∧ a.placeholders < 2
  fail : 2 < a.request ∧ a.request ≤ limit
  success : 4 < a.capacity ∧ a.capacity ≤ limit
  noGrowth : ∀ n ∈ a.noOps, n ≤ a.capacity
  room : 512 + 2*a.noOps.length ≤ 2^31

def value (t : Ty) (s : String) : Info := ⟨t,.prvalue,s⟩
def place (t : Ty) (s : String) : Info := ⟨t,.lvalue,s⟩
def lit (s : String) (n : Int) := Expr.lit (value .int s) n
def variableAt (t : Ty) (id s : String) := Expr.var (place t s) id
def load (t : Ty) (id s : String) :=
  Expr.cast (value t s) "LValueToRValue" (variableAt t id s)

def mutable (id s : String) :=
  Expr.unary (value (.ptr ty) s) "&" false (variableAt ty id s)
def constant (id s : String) :=
  Expr.unary (value (.ptr ty) s) "&" false (.cast (place ty s) "NoOp" (variableAt ty id s))

def external (id s : String) :=
  Expr.cast (place trackedTy s) "NoOp" (variableAt trackedTy id s)

def localDecl (id cls ctor pos : String) (args : List Expr) :=
  Stmt.seq [.decl (RecordLocal.binding id cls) (.construct (value (.record cls) pos) ctor args)]

def prologue (g : File) (a : Input) : List Stmt :=
  [localDecl g.plan planCls "_ZN10GrowthPlanC1Ev" (g.pos 3 14) [],
   localDecl g.vector cls ctorName (g.pos 4 14) [variableAt planTy g.plan (g.pos 4 16)],
   localDecl g.lhs trackedCls trackedCtorName (g.pos 5 11)
     [lit (g.pos 5 17) a.x, variableAt planTy g.plan g.argX],
   localDecl g.rhs trackedCls trackedCtorName (g.pos 6 11)
     [lit (g.pos 6 18) a.y, variableAt planTy g.plan g.argY]]

def modify (id fn s : String) (arg : Expr) :=
  Stmt.eval (.call (value .void s) fn [mutable id s,arg])

def pushes (g : File) : List Stmt :=
  [modify g.vector pushName (g.pos 7 3) (external g.lhs (g.pos 7 15)),
   modify g.vector pushName (g.pos 8 3) (external g.rhs (g.pos 8 15))]

def atIndex (id pos idx : String) (j : Nat) :=
  Expr.call (place trackedTy pos) atName [constant id pos,lit idx j]

def readValue (id pos idx : String) (j : Nat) :=
  Expr.cast (value .int pos) "LValueToRValue"
    (.member (place .int pos) (atIndex id pos idx j) valueId)

def readAddress (id addr pos idx : String) :=
  Expr.unary (value ptrTy addr) "&" false (atIndex id pos idx 0)

def save (g : File) :=
  Stmt.seq [.decl ⟨g.keep,ptrTy,false⟩
    (readAddress g.vector (g.pos 10 25) (g.pos 10 26) (g.pos 10 31))]

def assign (id s : String) (c : Charge) (rhs : Expr) :=
  c.assign (variableAt planTy id s) rhs (place .int s)

def disable (pos one : String) := Expr.unary (value .int pos) "-" false (lit one 1)

def neq (pos : String) (lhs rhs : Expr) := Expr.binary (value .bool pos) "!=" lhs rhs
def either (pos : String) (lhs rhs : Expr) := Expr.binary (value .bool pos) "||" lhs rhs

def count (id s : String) :=
  destructionCount (variableAt planTy id s) (value .int s) (place .int s)

def checkCounters (g : File) (row : Nat) (id : String) (code expected : Int) :=
  let atPos := g.pos row
  either (atPos 9)
    (neq (atPos 9) (load .int id (atPos 9)) (lit (atPos 17) code))
    (neq (atPos 23) (count g.plan (atPos 23)) (lit (atPos 38) expected))

def getter (id fn s : String) := Expr.call (value .int s) fn [constant id s]

def addressTest (g : File) (row shift : Nat) :=
  let atPos := g.pos row
  neq (atPos shift) (readAddress g.vector (atPos shift) (atPos (shift+1)) (atPos (shift+6)))
    (load ptrTy g.keep (atPos (shift+12)))

def copyTest (g : File) (a : Input) :=
  let atPos := g.pos 16
  let check := checkCounters g 16 g.copyCode 72 a.afterCopy
  let size := neq (atPos 43) (getter g.vector sizeName (atPos 43)) (lit (atPos 55) 2)
  let cap := neq (atPos 60) (getter g.vector capacityName (atPos 60)) (lit (atPos 76) 2)
  either (atPos 9) (either (atPos 9) (either (atPos 9) check size) cap) (addressTest g 16 81)

def moveTest (g : File) (a : Input) :=
  let atPos := g.pos 26
  let check := checkCounters g 26 g.moveCode 71 a.afterMove
  let test := neq (atPos 63) (readValue g.vector (atPos 63) (atPos 68) 0) (lit (atPos 80) a.x)
  either (atPos 9) (either (atPos 9) check (addressTest g 26 43)) test

def attempt (call : Stmt) (id : String) (test : Expr) (success error : Expr) :=
  Stmt.attempt (.block [call,.ret (some success)])
    [(some ⟨id,.int,false⟩,.block [.branch test (.block [.ret (some error)]) .skip])]

def copyAttempt (g : File) (a : Input) :=
  attempt (modify g.vector reserveName (g.pos 13 5) (lit (g.pos 13 15) a.request))
    g.copyCode (copyTest g a) (lit (g.pos 14 12) 1) (lit (g.pos 17 14) 2)

def moveAttempt (g : File) (a : Input) :=
  attempt (modify g.vector reserveMoveName (g.pos 23 5) (lit (g.pos 23 20) a.request))
    g.moveCode (moveTest g a) (lit (g.pos 24 12) 3) (lit (g.pos 27 14) 4)

def rollback (g : File) (a : Input) : List Stmt :=
  [save g,assign g.plan (g.pos 11 3) .copy (lit (g.pos 11 14) a.copies),copyAttempt g a,
   assign g.plan (g.pos 20 3) .copy (disable (g.pos 20 14) (g.pos 20 15)),
   assign g.plan (g.pos 21 3) .allocation (lit (g.pos 21 19) (a.placeholders+1 : Nat)),moveAttempt g a,
   assign g.plan (g.pos 30 3) .allocation (disable (g.pos 30 19) (g.pos 30 20))]

def reuse (g : File) (a : Input) : List Stmt :=
  [modify g.vector pushName (g.pos 31 3) (atIndex g.vector (g.pos 31 15) (g.pos 31 20) a.index),
   modify g.vector reserveMoveName (g.pos 32 3) (lit (g.pos 32 18) a.capacity)]

def redundant (g : File) (row : Nat) : List Nat → List Stmt
  | [] => []
  | n::ns => modify g.vector reserveName (g.pos row 3) (lit (g.pos row 13) n)
    :: redundant g (row+1) ns

def answer (g : File) (row : Nat) :=
  let atPos := g.pos row
  let x := readValue g.vector (atPos 10) (atPos 15) 0
  let y := readValue g.vector (atPos 30) (atPos 35) 1
  let z := readValue g.vector (atPos 46) (atPos 51) 2
  Expr.binary (value .int (atPos 10)) "+"
    (.binary (value .int (atPos 10)) "+" x
      (.binary (value .int (atPos 26)) "*" (lit (atPos 26) 2) y)) z

def script (g : File) (a : Input) :=
  prologue g a ++ pushes g ++ rollback g a ++ reuse g a ++ redundant g 33 a.noOps ++
    [.ret (some (answer g (33+a.noOps.length)))]

def Entry (p : Program) (g : File) (a : Input) :=
  initial p = .live [.exec (.block (script g a)),.endCall "main" .int] [] {}

end Theseus.Library.Mini.Caller
