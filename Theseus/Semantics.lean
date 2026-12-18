import Theseus.Control

namespace Theseus

/-- The fixed subrelation chooses source order whenever C++ permits a choice. -/
inductive Policy where
  | fixed | all

/-- A method's implicit object argument is sequenced before its explicit arguments. -/
def ArgumentOrder (p : Program) (name : String) (args : List Expr)
    (xs : List (Expr × Nat)) : Prop :=
  xs.Perm args.zipIdx ∧ (isMethod p name = true → xs.head? = args.zipIdx.head?)

/-- Sequencing obligations of built-in operators. The additional right-first
    derivation for ordinary arithmetic belongs to the unrestricted Step rules. -/
inductive BinaryPlan (i : Info) (a b : Expr) : String → Code → Prop where
  | conjunction : BinaryPlan i a b "&&" [.eval a, .choose i [.eval b] [.push (.num 0)]]
  | disjunction : BinaryPlan i a b "||" [.eval a, .choose i [.push (.num 1)] [.eval b]]
  | assignment : op ≠ "&&" → op ≠ "||" → isAssign op = true →
      BinaryPlan i a b op [.eval b, .eval a, .binary i op true]
  | ordinary : op ≠ "&&" → op ≠ "||" → isAssign op = false →
      BinaryPlan i a b op [.eval a, .eval b, .binary i op false]

inductive Select (i : Info) (yes no k : Code) (m : Memory) : Stack → State → Prop where
  | positive : truth v = .ok true → Select i yes no k m (v :: vs) (.live (yes ++ k) vs m)
  | negative : truth v = .ok false → Select i yes no k m (v :: vs) (.live (no ++ k) vs m)
  | error : truth v = .error f → Select i yes no k m (v :: vs) (checked i (.error f))
  | empty : Select i yes no k m [] (checked i (.error (.unsupported "empty operand stack")))

/-- The primitive can update storage (assignment), produce a value or report a fault.
    Neither the primitive nor the operand-order predicate knows the continuation. -/
def operands (rev : Bool) (x y : Value) := if rev then (x, y) else (y, x)

inductive BinaryResult (i : Info) (op : String) (rev : Bool) (k : Code) (m : Memory) :
    Stack → State → Prop where
  | ok : operands rev x y = (a, b) → binaryOp m i.ty op a b = .ok (m', v) →
      BinaryResult i op rev k m (x :: y :: vs) (.live k (v :: vs) m')
  | error : operands rev x y = (a, b) → binaryOp m i.ty op a b = .error f →
      BinaryResult i op rev k m (x :: y :: vs) (checked i (.error f))
  | empty : BinaryResult i op rev k m [] (invalid "missing operands")
  | single : BinaryResult i op rev k m [x] (invalid "missing operands")

/-- The leftmost instruction is active. The remaining instructions are its
    continuation. The last four rules add permitted alternatives. -/
inductive Step (p : Program) (mode : Policy) : State → State → Prop where
  | finish : Step p mode (.live [] vs m) (Theseus.finish vs)
  | skip : Step p mode (.live (.exec .skip :: k) vs m) (.live k vs m)
  | seq : Step p mode (.live (.exec (.seq ss) :: k) vs m)
      (.live (ss.map Instr.exec ++ k) vs m)
  | block : Step p mode (.live (.exec (.block ss) :: k) vs m)
      (.live (ss.map Instr.exec ++ .leave :: k) vs m.enter)
  | decl : Step p mode (.live (.exec (.decl x e) :: k) vs m)
      (.live (declareCode x e ++ k) vs (if needsTempScope x e then m.enter else m))
  | fieldInit : Step p mode (.live (.exec (.fieldInit x e) :: k) vs m)
      (.live (.eval e :: .initField e.info x :: k) vs m)
  | discard : Step p mode (.live (.exec (.eval e) :: k) vs m)
      (.live (.eval e :: .drop :: k) vs m)
  | ret : Step p mode (.live (.exec (.ret (some e)) :: k) vs m)
      (.live (.eval e :: .jump .ret :: k) vs m)
  | retVoid : Step p mode (.live (.exec (.ret none) :: k) vs m)
      (.live (.jump .ret :: k) (.unit :: vs) m)
  | branch : Step p mode (.live (.exec (.branch t a b) :: k) vs m)
      (.live (.eval t :: .choose t.info [.exec a] [.exec b] :: k) vs m)
  | loop : Step p mode (.live (.exec (.loop t b inc first) :: k) vs m)
      (.live ((if first then loopTest t b inc else loopBody t b inc) ++ k) vs m)
  | brk : Step p mode (.live (.exec .brk :: k) vs m) (.live (unwind .brk k) vs m)
  | cont : Step p mode (.live (.exec .cont :: k) vs m) (.live (unwind .cont k) vs m)
  | lit : Step p mode (.live (.eval (.lit i n) :: k) vs m)
      (.live k (literal i n :: vs) m)
  | var : Step p mode (.live (.eval (.var i x) :: k) vs m) (readVar i x k vs m)
  | cast : Step p mode (.live (.eval (.cast i c e) :: k) vs m)
      (.live (.eval e :: .cast i c :: k) vs m)
  | unary : Step p mode (.live (.eval (.unary i op post e) :: k) vs m)
      (.live (.eval e :: .unary i op post :: k) vs m)
  | binary : BinaryPlan i a b op plan → Step p mode (.live (.eval (.binary i op a b) :: k) vs m)
      (.live (plan ++ k) vs m)
  | cond : Step p mode (.live (.eval (.cond i t a b) :: k) vs m)
      (.live (.eval t :: .choose i [.eval a] [.eval b] :: k) vs m)
  | call : Step p mode (.live (.eval (.call i f args) :: k) vs m)
      (.live (callCode i f args.zipIdx ++ k) vs m)
  | initList : Step p mode (.live (.eval (.initList i xs) :: k) vs m)
      (.live (xs.map Instr.eval ++ .pack xs.length :: k) vs m)
  | newObj : Step p mode (.live (.eval (.newObj i n e) :: k) vs m)
      (.live (newCode i n e ++ k) vs m)
  | deleteObj : Step p mode (.live (.eval (.deleteObj i arr e) :: k) vs m)
      (.live (.eval e :: .free i arr :: k) vs m)
  | member : Step p mode (.live (.eval (.member i e f) :: k) vs m)
      (.live (.eval e :: .field i f :: k) vs m)
  | construct : Step p mode (.live (.eval (.construct i f args) :: k) vs m)
      (.live (ctorCode i f args.zipIdx ++ k) vs m)
  | cleanup : Step p mode (.live (.eval (.cleanup _i e) :: k) vs m)
      (.live (.eval e :: .leave :: k) vs m.enter)
  | push : Step p mode (.live (.push v :: k) vs m) (.live k (v :: vs) m)
  | drop : Step p mode (.live (.drop :: k) vs m) (.live k vs.tail m)
  | bind : Step p mode (.live (.bind i x :: k) vs m) (declare i x k vs m)
  | bindOuter : Step p mode (.live (.bindOuter i x :: k) vs m) (declareOuter i x k vs m)
  | choose : Select i a b k m vs t → Step p mode (.live (.choose i a b :: k) vs m) t
  | again : Step p mode (.live (.again t b inc :: k) vs m)
      (.live (.exec inc :: (loopTest t b inc ++ k)) vs m)
  | jump : Step p mode (.live (.jump j :: k) vs m) (.live (unwind j k) vs m)
  | fall : Step p mode (.live (.endCall f t :: k) vs m) (fallthrough f t k vs m)
  | convert : Step p mode (.live (.cast i c :: k) vs m) (applyCast i c k vs m)
  | applyUnary : Step p mode (.live (.unary i op post :: k) vs m)
      (Theseus.applyUnary i op post k vs m)
  | applyBinary : BinaryResult i op rev k m vs t → Step p mode (.live (.binary i op rev :: k) vs m) t
  | invoke : Step p mode (.live (.invoke i f order :: k) vs m)
      (Theseus.invoke p i f order k vs m)
  | pack : Step p mode (.live (.pack n :: k) vs m)
      (.live k (.list (vs.take n).reverse :: vs.drop n) m)
  | alloc : Step p mode (.live (.alloc i arr init :: k) vs m) (allocate i arr init k vs m)
  | heapObject : Step p mode (.live (.heapObject i :: k) vs m) (Theseus.heapObject i k vs m)
  | free : Step p mode (.live (.free i arr :: k) vs m) (deallocate i arr k vs m)
  | leave : Step p mode (.live (.leave :: k) vs m) (.live (cleanupCode m ++ k) vs m)
  | expire : Step p mode (.live (.expire :: k) vs m) (.live k vs m.leave)
  | field : Step p mode (.live (.field i f :: k) vs m) (readField i f k vs m)
  | initField : Step p mode (.live (.initField i x :: k) vs m) (initializeField i x k vs m)
  | beginCtor : Step p mode (.live (.construct i f order :: k) vs m)
      (constructObject p i f order k vs m)
  | register : Step p mode (.live (.register d obj :: k) vs m)
      (.live k (obj :: vs) (m.onExit d obj))
  | destroy : Step p mode (.live (.destroy d obj :: k) vs m) (destroyObject p d obj k vs m)
  | endObject : Step p mode (.live (.endObject obj :: k) vs m) (.live k vs (m.endRecord obj))
  | promote : Step p mode (.live (.promote i :: k) vs m) (promoteObject i k vs m)
  | rightFirst : mode = .all → reversible op = true →
      Step p mode (.live (.eval (.binary i op a b) :: k) vs m)
        (.live (.eval b :: .eval a :: .binary i op true :: k) vs m)
  | callOrder : mode = .all → ArgumentOrder p f args xs →
      Step p mode (.live (.eval (.call i f args) :: k) vs m)
        (.live (callCode i f xs ++ k) vs m)
  | ctorOrder : mode = .all → f.startsWith "{}" = false → xs.Perm args.zipIdx →
      Step p mode (.live (.eval (.construct i f args) :: k) vs m)
        (.live (ctorCode i f xs ++ k) vs m)
  | onePastEq : mode = .all → (op = "==" ∨ op = "!=") → Memory.unspecifiedEq m x y = true →
      Step p mode (.live (.binary i op rev :: k) (.ptr x :: .ptr y :: vs) m)
        (.live k (boolean (op == "==") :: vs) m)

inductive Reaches (p : Program) (mode : Policy) : State → State → Prop where
  | refl : Reaches p mode s s
  | cons : Step p mode s t → Reaches p mode t u → Reaches p mode s u

/-- A derivation with an exact transition count, including administrative steps. -/
inductive Steps (p : Program) (mode : Policy) : Nat → State → State → Prop where
  | refl : Steps p mode 0 s s
  | cons : Step p mode s t → Steps p mode n t u → Steps p mode (n+1) s u

def OutcomeOf (p : Program) (o : Outcome) : Prop :=
  ∃ t, Reaches p .all (initial p) t ∧ Final t o

end Theseus
