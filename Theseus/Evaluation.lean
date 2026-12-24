import Theseus.Control
import Theseus.Sequencing

/-! Scalar reductions and the permitted evaluation orders for nested calls. -/

namespace Theseus.Scalar

def integral : Ty → Bool
  | .uchar | .int | .uint | .long | .ulong | .bool => true
  | _ => false

def conversion (kind : String) : Bool :=
  ["NoOp", "LValueToRValue", "IntegralCast", "IntegralToBoolean"].contains kind

def join? (i : Info) (op : String) : Option Join :=
  if reversible op then some (.free i op)
  else if [",", "<<", ">>"].contains op then some (.ordered i op)
  else if op == "&&" then some (.logical i true)
  else if op == "||" then some (.logical i false)
  else none

/-- The grammar of one scalar region in the elaborated AST. The only
writes in this grammar are inside a called function. In particular there
is no rule for an exposed assignment or increment, even on different
objects. Scheduling cannot resolve an unsequenced conflict. Other calls retain the existing parameter-group semantics. -/
inductive Form (p : Program) : Expr → Term → Prop where
  | lit : integral i.ty → Form p (.lit i n) (.atom (.lit i n))
  | var : integral i.ty → Form p (.var i x) (.atom (.var i x))
  | call : integral i.ty → isMethod p f = false →
      Form p (.call i f []) (.atom (.call i f []))
  | invoke : integral i.ty → isMethod p f = false → Form p e t →
      Form p (.call i f [e]) (.one (.invoke i f) t)
  | cast : integral i.ty → conversion kind → Form p e t →
      Form p (.cast i kind e) (.one (.cast i kind) t)
  | binary : integral i.ty → join? i op = some j → Form p a l → Form p b r →
      Form p (.binary i op a b) (.two j l r)

/-- The additional entry rule is for unsequenced forks containing an
invocation. Ordered roots descend normally until such a fork is reached. -/
def Term.hasCall : Term → Bool
  | .atom (.call ..) | .one (.invoke ..) _ => true
  | .one _ t => t.hasCall
  | .two _ l r => l.hasCall || r.hasCall
  | _ => false

def Region (p : Program) (i : Info) (op : String) (a b : Expr) (t : Term) : Prop :=
  reversible op = true ∧ Form p (.binary i op a b) t ∧ t.hasCall = true

/-- Execute a single reduction using the same primitive instructions,
memory and call frames as the enclosing program. The continuation holds
all other work in the region, including already computed operand values. -/
def launch (k : Code) (vs : Stack) (m : Memory) (pick : Pick) : State :=
  let next := Instr.resumeScalar pick.2 :: k
  match pick.1 with
  | .eval e => .live (.eval e :: next) vs m
  | .apply (.cast i kind) v => .live (.cast i kind :: next) (v :: vs) m
  | .apply (.invoke i f) v => .live (.invoke i f [0] :: next) (v :: vs) m
  | .combine (.free i op) l r | .combine (.ordered i op) l r =>
    .live (.binary i op false :: next) (r :: l :: vs) m
  | .combine (.logical ..) _ r => .live next (r :: vs) m
  | .short (.logical i _) l =>
    .live (.choose i [.push (boolean true)] [.push (boolean false)] :: next) (l :: vs) m
  | .short _ _ => invalid "invalid short-circuit context"

inductive Resume (c : Context) (k : Code) (m : Memory) : Stack → State → Prop where
  | empty : Resume c k m [] (invalid "missing scalar result")
  | done : c.fill v = .done w → Resume c k m (v :: vs) (.live k (w :: vs) m)
  | next : Ready false (c.fill v) a d →
      Resume c k m (v :: vs) (launch k vs m (a,d))

end Theseus.Scalar

namespace Theseus

/-- N4861 [conv.lval]/3, [dcl.init.ref]/5 and [conv.integral]. A load
    captures a value at a specific point. A qualification conversion can
    preserve the location. Neither creates a temporary or a scope. -/
def chainCast (i : Info) (kind : String) : Bool :=
  match i.ty with
  | .uchar | .int | .uint | .long | .ulong | .bool | .ptr _ =>
    ["NoOp", "LValueToRValue", "IntegralCast", "IntegralToBoolean", "PointerToBoolean"].contains kind
  | _ => false

/-- Split only chains originating in a direct free call. In particular
    a load from a plain variable is not itself a nested call. -/
def argumentCall (p : Program) : Expr → Bool
  | .call _ f _ | .specialization _ f _ => !isMethod p f
  | .cast i kind child => chainCast i kind && argumentCall p child
  | _ => false

/-- [intro.execution]/10–11 and [expr.call]/8. Each argument and all its
    conversions must finish before the caller can run. Receiver evaluation,
    temporary materialization and multi-argument calls stay together. -/
def callChain (p : Program) (slot : Nat) : Expr → List CallStage → List CallStage
  | e@(.call i f [child]), tail | e@(.specialization i f [child]), tail =>
    if !isMethod p f && argumentCall p child then
      callChain p slot child (.parent slot i (.invoke f) :: tail)
    else .start slot e :: tail
  | e@(.cast i kind child), tail =>
    if chainCast i kind && argumentCall p child then
      callChain p slot child (.parent slot i (.convert kind) :: tail)
    else .start slot e :: tail
  | e, tail => .start slot e :: tail

def callChains (p : Program) (tree : CallTree) : List (List CallStage) :=
  tree.leaves.zipIdx.map fun (e, slot) => callChain p slot e []

/-- Avoid duplicating the ordinary leaf permutations on flat trees. -/
def nestedChains (p : Program) (tree : CallTree) : Option (List (List CallStage)) :=
  let chains := callChains p tree
  if chains.any (fun xs => xs.length > 1) then some chains else none

/-- The newest value of a slot shadows only its own child. There is no
    reevaluation of the child, nor an extra scope between invocations. -/
inductive CallPlan (tree : CallTree) (saved : CallResults) (k : Code) (vs : Stack) (m : Memory) :
    List CallStage → State → Prop where
  | start : CallPlan tree saved k vs m (.start slot e :: todo)
      (.live (.eval e :: .saveCall tree slot todo saved :: k) vs m)
  | parent : saved.lookup slot = some v →
      CallPlan tree saved k vs m (.parent slot i (.invoke f) :: todo)
        (.live (.invoke i f [0] :: .saveCall tree slot todo saved :: k) (v :: vs) m)
  | convert : saved.lookup slot = some v →
      CallPlan tree saved k vs m (.parent slot i (.convert kind) :: todo)
        (.live (.cast i kind :: .saveCall tree slot todo saved :: k) (v :: vs) m)
  | replay : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) = some vals →
      CallPlan tree saved k vs m [] (.live (tree.replay vals ++ k) vs m)
  | missing : saved.lookup slot = none →
      CallPlan tree saved k vs m (.parent slot i f :: todo) (invalid "missing argument result")
  | incomplete : (List.range tree.leaves.length).mapM (fun slot => saved.lookup slot) = none →
      CallPlan tree saved k vs m [] (invalid "missing call tree result")

inductive SaveCall (tree : CallTree) (slot : Nat) (todo : List CallStage)
    (saved : CallResults) (k : Code) (m : Memory) : Stack → State → Prop where
  | empty : SaveCall tree slot todo saved k m [] (invalid "missing call result")
  | result : CallPlan tree ((slot, v) :: saved) k vs m todo out →
      SaveCall tree slot todo saved k m (v :: vs) out

end Theseus
