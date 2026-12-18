import Theseus.Syntax

/-! The input of the validator is the actual core AST. This pass checks a
restricted typing and effect discipline. Arithmetic, lifetime, handler and
allocation preconditions are checked by the local rules in a second pass. -/
namespace Theseus.CoreLife

abbrev Env := List Param
abbrev Gap := Option (String × String)

def declared (e : Env) (x : String) (ty : Ty) : Bool :=
  e.any fun p => p.id == x && p.ty == ty

def recordOf (p : Program) (ty : Ty) : Option Record :=
  match ty with
  | .record n => p.records.find? (·.name == n)
  | _ => none

def receiver (n : String) : Param := ⟨"this",.ptr (.record n),false⟩

def signature (p : Program) (t : Ty) (f : String) (args : List Expr) : Bool :=
  let name := match f.toList with
    | '{' :: '}' :: cs => String.ofList cs
    | _ => f
  (recordOf p t).any fun r =>
    if name.isEmpty then args.isEmpty && r.fields.isEmpty
    else p.funcs.any fun fn =>
      fn.name == name && fn.result == .void &&
      fn.params.head? == some (receiver r.name) &&
      fn.params.tail.length == args.length &&
      (fn.params.tail.zip args).all fun (x,a) =>
        x.ty == a.info.ty && (!x.isRef || a.info.cat == .lvalue)

/-- Only an int reference reached via the current receiver can be a
compound-assignment target. This does not assert exclusive access. -/
def shared (p : Program) : Expr → Bool
  | .member _ (.unary i "*" false (.cast _ "LValueToRValue" (.var _ "this"))) id =>
    (recordOf p i.ty).any (fun r => r.fields.contains ⟨id,.int,true⟩)
  | _ => false

/-- A handler may restore a separate, non-reference integer even
while the selected record is absent. The RHS cannot inspect the gap. -/
def resetLocal (e : Env) : Expr → Bool
  | .binary i "=" (.var j x) (.lit k _) =>
      i.ty == .int && j.ty == .int && k.ty == .int && e.contains ⟨x,.int,false⟩
  | _ => false

mutual
def exprOK (p : Program) (e : Env) : Expr → Bool
  | .lit i n => i.ty == .int && -(2^31) ≤ n && n < 2^31
  | .var i x => declared e x i.ty
  | .cast i "LValueToRValue" x => i.ty == x.info.ty && exprOK p e x
  | .member i a f => ((recordOf p a.info.ty).any fun r => declared r.fields f i.ty) &&
      exprOK p e a
  | .unary i "*" false a => a.info.ty == .ptr i.ty && exprOK p e a
  | .unary i "&" false a => i.ty == .ptr a.info.ty && exprOK p e a
  | .unary _ "++" true (.var i x) => i.ty == .int && e.contains ⟨x,.int,false⟩
  | .binary i op a b =>
    (["==","!=",","].contains op || (["*=","+="].contains op && shared p a) ||
      resetLocal e (.binary i op a b)) &&
    exprOK p e a && exprOK p e b
  | .construct i name args => signature p i.ty name args && argsOK p e args
  | .raise _ (some x) => x.info.ty == .int && exprOK p e x
  | .raise _ none => true
  | .cleanup _ x => exprOK p e x
  | _ => false
def argsOK (p : Program) (e : Env) : List Expr → Bool
  | [] => true
  | a :: xs => exprOK p e a && argsOK p e xs
end

def noReturnArg : Expr → Bool
  | .binary _ "," (.raise ..) _ | .raise .. => true
  | _ => false

def throwsDirect : Stmt → Bool
  | .eval (.raise ..) => true
  | _ => false

/-- Placement in a gap is restricted to the selected name. Do not allow an old member load as one of its arguments. -/
def gapArg : Expr → Bool
  | .lit .. | .var .. | .unary _ "++" true (.var ..) => true
  | .binary _ "," (.raise _ none) (.lit ..) => true
  | .binary _ "," (.raise _ (some (.lit ..))) (.lit ..) => true
  | _ => false

def effect (p : Program) (e : Env) (g : Gap) (a : Expr) : Option Gap := do
  let a := match a with | .cleanup _ x => x | x => x
  match a with
  | .endClass _ x n =>
    guard (g.isNone && declared e x (.record n))
    return some (x,n)
  | .placeClass _ x n init =>
    guard (g == some (x,n) && declared e x (.record n))
    let .construct i _ args := init | none
    guard (i.ty == .record n && args.all gapArg && exprOK p e init)
    return if args.any noReturnArg then g else none
  | x =>
    guard ((g.isNone || throwsDirect (.eval x) || resetLocal e x) && exprOK p e x)
    return g

def extend (e : Env) (x : Param) : Option Env := do
  guard (!x.id.isEmpty && !(e.any (·.id == x.id)))
  return x :: e

/- A successful flow judgment returns the declaration awaiting repair,
if any. In a try the handler starts with the incoming obligation. This
simple syntactic rule is refined by the real continuation obligations. -/
mutual
def flow (p : Program) (e : Env) (g : Gap) : Stmt → Option Gap
  | .skip => some g
  | .seq xs | .block xs => sequenceFlow p e g xs
  | .eval a => effect p e g a
  | .fieldInit f a => do
    guard (g.isNone && f.ty == a.info.ty && exprOK p e a &&
      e.any fun x => match x.ty with
      | .ptr t => x.id == "this" && (recordOf p t).any (fun r => r.fields.contains f)
      | _ => false)
    return g
  | .branch test y n => do
    guard (g.isNone && exprOK p e test)
    let a ← flow p e g y
    let b ← flow p e g n
    guard (a == b)
    return a
  | .attempt body [(x,handler)] => do
    let e' ← match x with
      | none => some e
      | some v => do
        guard (v.ty == .int)
        extend e v
    let a ← flow p e g body
    let b ← flow p e' g handler
    guard (a == b || throwsDirect body)
    return b
  | .ret (some a) => do
    guard (g.isNone && exprOK p e a)
    return g
  | _ => none
def sequenceFlow (p : Program) (e : Env) (g : Gap) : List Stmt → Option Gap
  | [] => some g
  | s :: ss => do
    match s with
    | .decl x a | .seq [.decl x a] =>
      guard (g.isNone && x.ty == a.info.ty && exprOK p e a)
      let more ← extend e x
      sequenceFlow p more g ss
    | _ =>
      let h ← flow p e g s
      sequenceFlow p e h ss
end

def ordinary (p : Program) (r : Record) : Bool :=
  !r.name.isEmpty && r.virtuals.isEmpty && !r.virtualDtor && r.aggregateTails.isEmpty &&
  (r.fields.map Param.id).eraseDups.length == r.fields.length &&
  (r.fields.all fun f => !f.id.isEmpty && !f.id.startsWith "virtual:" &&
    !f.id.startsWith "base:" && (f.ty == .int || (!f.isRef && (recordOf p f.ty).isSome))) &&
  r.dtor.any fun d => !d.isEmpty && p.funcs.any fun fn =>
    fn.name == d && fn.params == [receiver r.name] && fn.result == .void

def procedure (p : Program) (fn : Func) : Bool :=
  (if fn.name == "main" then fn.params.isEmpty && fn.result == .int
   else fn.result == .void && (fn.params.tail.all (·.ty == .int)) &&
     (p.records.any fun r => fn.params.head? == some (receiver r.name))) &&
  (fn.params.map Param.id).eraseDups.length == fn.params.length &&
  flow p fn.params none fn.body == some none

def screen (p : Program) : Bool :=
  p.moduleLink.isNone && p.constantFns.isEmpty &&
  p.funcs.any (·.name == "main") &&
  (p.funcs.map Func.name).eraseDups.length == p.funcs.length &&
  (p.records.map Record.name).eraseDups.length == p.records.length &&
  p.records.all (ordinary p) && p.funcs.all (procedure p)

structure Fragment (p : Program) : Prop where
  single : p.moduleLink = none
  runtime : p.constantFns = []
  main : ∃ f ∈ p.funcs, f.name = "main"
  methods : (p.funcs.map Func.name).eraseDups.length = p.funcs.length
  types : (p.records.map Record.name).eraseDups.length = p.records.length
  objects : ∀ r ∈ p.records, ordinary p r = true
  bodies : ∀ f ∈ p.funcs, procedure p f = true

theorem screen_sound (h : screen p = true) : Fragment p := by
  simp [screen, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := h
  exact ⟨a,b,c,d,e,f,g⟩

end Theseus.CoreLife
