import Theseus.ScalarMachine
import Theseus.ExceptionSearch
import Theseus.ClassPlacement
import Theseus.Placement
import Theseus.DefaultDeclaration
import Theseus.Rollback
import Theseus.NewArray
import Theseus.ArrayDeclaration
import Theseus.Aggregate
import Theseus.Exceptions
import Theseus.CallChains
import Theseus.Unions
import Theseus.Extension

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
      BinaryPlan i a b op (ordinaryCode i op a b)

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

inductive FieldPlan (dest : Option Value) (x : Param) :
    Expr → Code → Stack → Memory → State → Prop where
  | direct : (∀ i a, e ≠ .cleanup i a) → FieldPlan dest x e k vs m
      (startField e.info dest x e k vs m)
  | temporary : FieldPlan dest x (.cleanup i a) k vs m
      (startField i dest x a (.leave :: k) vs m.enter)

/-- A bad field destination aborts before any initializer is evaluated.
    A valid one supplies the address, element type and extent to the rule. -/
inductive MemberPlan (i : Info) (start : Addr → Ty → Nat → State) :
    Checked (Addr × Ty × Nat) → State → Prop where
  | ready : MemberPlan i start (.ok (a, ty, n)) (start a ty n)
  | error : MemberPlan i start (.error f) (checked i (.error f))

/-- [basic.scope.pdecl], [intro.execution]. An object receives storage
    before any argument runs. The temporary scope transfers that same
    allocation out before the argument destructors run. -/
inductive Declaration (x : Param) (k : Code) (vs : Stack) (m : Memory) : Expr → State → Prop where
  | reference : x.isRef = true → ReferencePlan x k vs m e t → Declaration x k vs m e t
  | array : x.isRef = false → arrayType x.ty = true →
      Declaration x k vs m e (.live (.exec (.arrayDecl x e) :: k) vs m)
  | direct : x.isRef = false → arrayType x.ty = false → (∀ i a, e ≠ .cleanup i a) →
      m.reserveLocal x = .ok (m', a) →
      Declaration x k vs m e (.live (.eval e :: .initLocal e.info x a :: k) vs m')
  | temporary : x.isRef = false → arrayType x.ty = false →
      m.enter.reserveLocal x = .ok (m', a) →
      Declaration x k vs m (.cleanup i init)
        (.live (.eval init :: .initLocal i x a :: .push (.loc a) :: .promote i ::
          .bindOuter i {x with isRef := true} :: .leave :: k) vs m')
  | failure : x.isRef = false → arrayType x.ty = false → (∀ i a, e ≠ .cleanup i a) →
      m.reserveLocal x = .error f → Declaration x k vs m e (checked e.info (.error f))
  | tempFailure : x.isRef = false → arrayType x.ty = false →
      m.enter.reserveLocal x = .error f →
      Declaration x k vs m (.cleanup i init) (checked i (.error f))

/-- Scalar completion performs the initializing store. Class completion
    requires identity with the result that has finished construction. -/
inductive Initialization (i : Info) (x : Param) (a : Addr) (k : Code) (m : Memory) :
    Stack → State → Prop where
  | scalar : (∀ name, x.ty ≠ .record name) → m.initScalar a v = .ok m' →
      Initialization i x a k m (v :: vs) (.live k vs m')
  | failure : (∀ name, x.ty ≠ .record name) → m.initScalar a v = .error f →
      Initialization i x a k m (v :: vs) (checked i (.error f))
  | constructed : x.ty = .record name → (v == .loc a && m.phaseAt a.block == some .live) = true →
      Initialization i x a k m (v :: vs) (.live k vs m)
  | wrongObject : x.ty = .record name → (v == .loc a && m.phaseAt a.block == some .live) = false →
      Initialization i x a k m (v :: vs)
        (checked i (.error (.unsupported "initializer did not construct the named result object")))
  | empty : Initialization i x a k m [] (checked i (.error (.unsupported "empty operand stack")))

/-- [class.cdtor]/3. The shape of an upcast and its legality at this
    particular time are separate. The final target need not have started. -/
inductive BaseConversion (p : Program) (i : Info) (path : BasePath) (k : Code) (m : Memory) :
    Stack → State → Prop where
  | ok : m.baseCast path v = .ok target →
      (∀ route, RequiredBase p m v path route → ActiveBase m v route) →
      BaseConversion p i path k m (v :: vs) (.live k (target :: vs) m)
  | inactive : m.baseCast path v = .ok target →
      RequiredBase p m v path route → ¬ ActiveBase m v route →
      BaseConversion p i path k m (v :: vs)
        (checked i (.error (.ub "base conversion through an object outside its lifetime")))
  | failure : m.baseCast path v = .error f →
      BaseConversion p i path k m (v :: vs) (checked i (.error f))
  | empty : BaseConversion p i path k m [] (checked i (.error (.unsupported "empty operand stack")))

theorem BaseConversion.null (p : Program) (i : Info) (path : BasePath) (k : Code)
    (m : Memory) (vs : Stack) :
    BaseConversion p i path k m (.ptr .null :: vs) (.live k (.ptr .null :: vs) m) := by
  refine .ok (Memory.baseCast_null m path) ?_
  intro route hr
  cases hr with
  | via _ hc _ => contradiction

/-- [class.dtor]/14. Completion removes access to this subobject. Only
    completion of the storage owner releases the entire allocation. -/
inductive ObjectEnd (m : Memory) : Value → Memory → Prop where
  | nested {a : Addr} {b : Block} : m.blocks[a.block]? = some (some b) → b.storage = .member →
      ObjectEnd m (.loc a) {m with
        blocks := m.blocks.setIfInBounds a.block (some {b with
          phase := .ended, scalarPrefix := none, destructor := none})}
  | release : (∀ a b, obj = .loc a → m.blocks[a.block]? = some (some b) → b.storage ≠ .member) →
      ObjectEnd m obj (m.endRecord obj)

/-- The leftmost instruction is active. The remaining instructions are its
    continuation. The final rules add permitted alternatives. -/
inductive Step (p : Program) (mode : Policy) : State → State → Prop where
  | finish : Step p mode (.live [] vs m) (Theseus.finish vs)
  | initModule : Step p mode (.live (.initModule link :: k) vs m)
      (.live (moduleCode link ++ k) vs m)
  | initUnit : Step p mode (.live (.initUnit gs :: k) vs m)
      (.live (gs.filterMap dynamicInit ++ k) vs m)
  | skip : Step p mode (.live (.exec .skip :: k) vs m) (.live k vs m)
  | seq : Step p mode (.live (.exec (.seq ss) :: k) vs m)
      (.live (ss.map Instr.exec ++ k) vs m)
  | block : Step p mode (.live (.exec (.block ss) :: k) vs m)
      (.live (ss.map Instr.exec ++ .leave :: k) vs m.enter)
  | decl : Declaration x k vs m e t → Step p mode (.live (.exec (.decl x e) :: k) vs m) t
  | uninit : DefaultDeclaration i x k vs m t →
      Step p mode (.live (.exec (.uninit i x) :: k) vs m) t
  | arrayDecl : ArrayDeclaration p x e k vs m t →
      Step p mode (.live (.exec (.arrayDecl x e) :: k) vs m) t
  | unionDecl : UnionDeclaration i x fields init k vs m t →
      Step p mode (.live (.exec (.unionDecl i x fields init) :: k) vs m) t
  | unionAssign : UnionPlan i (.named owner) k vs m (some (field, rhs)) t →
      Step p mode (.live (.exec (.unionAssign i owner field rhs) :: k) vs m) t
  | constDecl : Step p mode (.live (.exec (.constDecl x e) :: k) vs m)
      (.live (.exec (.decl x e) :: .restoreConstant e.info x m :: k) vs m.constantContext)
  | fieldDefault : Step p mode (.live (.exec (.fieldDefault i x) :: k) vs m)
      (.live (.defaultField i none x :: k) vs m)
  | fieldInit : Step p mode (.live (.exec (.fieldInit x e) :: k) vs m)
      (.live (setupField x e :: k) vs m)
  | arrayCopy : Step p mode (.live (.exec (.arrayCopy i x src ctor) :: k) vs m)
      (.live (.eval src :: .copyBegin i x ctor :: k) vs m)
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
  | arrayFor : Step p mode (.live (.exec (.arrayFor x a b) :: k) vs m)
      (.live (.eval a :: .rangeBegin a.info x b :: k) vs m)
  | rangeBegin : Step p mode (.live (.rangeBegin i x b :: k) vs m)
      (Theseus.rangeBegin i x b k vs m)
  | rangeDone : Step p mode (.live (.rangeNext i x b arr index 0 :: k) vs m) (.live k vs m)
  | rangeItem : Step p mode (.live (.rangeNext i x b arr index (n+1) :: k) vs m)
      (Theseus.rangeItem i x b arr index n k vs m)
  | publish : MP.Permitted ⟨payload, rel, acq⟩ true out →
      Step p mode (.live (.exec (.publish i data result payload rel acq) :: k) vs m)
        (finishPublication i data result payload out k vs m)
  | attempt : Step p mode (.live (.exec (.attempt b hs) :: k) vs m)
      (.live (.exec b :: .handler hs vs :: k) vs m)
  | brk : Step p mode (.live (.exec .brk :: k) vs m) (.live (unwind .brk k) vs m)
  | cont : Step p mode (.live (.exec .cont :: k) vs m) (.live (unwind .cont k) vs m)
  | lit : Step p mode (.live (.eval (.lit i n) :: k) vs m)
      (.live k (literal i n :: vs) m)
  | fpLit : Step p mode (.live (.eval (.fpLit i decimal) :: k) vs m)
      (readFloat i decimal k vs m)
  | isConstant : Step p mode (.live (.eval (.isConstant i) :: k) vs m)
      (.live k (boolean m.inConstant :: vs) m)
  | specialization : Step p mode (.live (.eval (.specialization i fn args) :: k) vs m)
      (.live (.eval (.call i fn args) :: k) vs m)
  | var : Step p mode (.live (.eval (.var i x) :: k) vs m) (readVar i x k vs m)
  | cast : Step p mode (.live (.eval (.cast i c e) :: k) vs m)
      (.live (.eval e :: .cast i c :: k) vs m)
  | baseCast : Step p mode (.live (.eval (.baseCast i path e) :: k) vs m)
      (.live (.eval e :: .baseCast i path :: k) vs m)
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
  | arrayAt : Step p mode (.live (.eval (.arrayAt i a ix) :: k) vs m)
      (.live (.eval a :: .eval ix :: .arrayAt i a.info.ty :: k) vs m)
  | arrayIndex : Step p mode (.live (.arrayAt i ty :: k) vs m) (Theseus.arrayAt i ty k vs m)
  | recordArray : Step p mode (.live (.eval (.recordArray i xs fill) :: k) vs m)
      (.live (.startArray i false xs fill :: k) vs m)
  | place : Placement i x k vs m (some e) t →
      Step p mode (.live (.eval (.place i x (some e)) :: k) vs m) t
  | placeDefault : Placement i x k vs m none t →
      Step p mode (.live (.eval (.place i x none) :: k) vs m) t
  | commitPlacement : Step p mode (.live (.commitPlacement i x a :: k) vs m)
      (.live (.initLocal i ⟨x, .int, false⟩ a :: .push (.ptr a) :: k) vs m)
  | abortPlacement : PlacementAbort i x a k vs m t →
      Step p mode (.live (.abortPlacement i x a :: k) vs m) t
  | endInt : Memory.SelectedTransition m x .destroy result →
      Step p mode (.live (.eval (.endInt i x) :: k) vs m) (endIntCode i k vs result)
  | placeClass : ClassPlacement p i m x name e k vs t →
      Step p mode (.live (.eval (.placeClass i x name e) :: k) vs m) t
  | endClass : ClassSelection p i m x name (ExplicitDestruction p i m k vs) t →
      Step p mode (.live (.eval (.endClass i x name) :: k) vs m) t
  | commitClass : ClassUpdate p i m key .publish (fun out => .live k (.ptr key.addr :: vs) out) t →
      Step p mode (.live (.commitClass i key :: k) vs m) t
  | retireClass : ClassRetirement p i m key k vs t →
      Step p mode (.live (.retireClass i key :: k) vs m) t
  | finishClass : ClassUpdate p i m key (.retire i.atLoc) (fun out => .live k vs out) t →
      Step p mode (.live (.finishClass i key :: k) vs m) t
  | newObj : Step p mode (.live (.eval (.newObj i none e) :: k) vs m)
      (.live (newObjectCode i e ++ k) vs m)
  | newArray : Step p mode (.live (.eval (.newObj i (some n) e) :: k) vs m)
      (.live (.eval n :: .allocateArray i e :: k) vs m)
  | deleteObj : Step p mode (.live (.eval (.deleteObj i arr e) :: k) vs m)
      (.live (.eval e :: .free i arr :: k) vs m)
  | member : Step p mode (.live (.eval (.member i e f) :: k) vs m)
      (.live (.eval e :: .field i f :: k) vs m)
  | aggregate : AggregateInit i form xs k vs (aggregateSite p i k m) t →
      Step p mode (.live (.eval (.aggregate i form xs) :: k) vs m) t
  | construct : Step p mode (.live (.eval (.construct i f args) :: k) vs m)
      (.live (ctorCode i f args.zipIdx ++ k) vs m)
  | extended : Step p mode (.live (.eval (.extended i e) :: k) vs m)
      (.live (.eval e :: .cast i "MaterializeTemporaryExpr" :: .markExtension i :: k) vs m)
  | cleanup : Step p mode (.live (.eval (.cleanup _i e) :: k) vs m)
      (.live (.eval e :: .leave :: k) vs m.enter)
  | raise : Step p mode (.live (.eval (.raise i (some e)) :: k) vs m)
      (.live (.eval e :: .throwValue i e.info.ty :: k) vs m)
  | rethrow : ExceptionEntry (rethrow k vs m) t →
      Step p mode (.live (.eval (.raise i none) :: k) vs m) t
  | throwValue : ThrowValue i k m ty vs out → ExceptionEntry out t →
      Step p mode (.live (.throwValue i ty :: k) vs m) t
  | unwindCleanup : nextUnwind ex k = .cleanup code rest →
      Step p mode (.live (.propagate ex :: k) vs m) (.live (code ++ .propagate ex :: rest) vs m)
  | catchException : nextUnwind ex k = .handle x body rest saved →
      Step p mode (.live (.propagate ex :: k) vs m) (Theseus.catchException ex x body rest saved m)
  | terminate : nextUnwind ex k = .stop reason →
      Step p mode (.live (.propagate ex :: k) vs m) (.final (.terminated reason))
  | handler : Step p mode (.live (.handler hs saved :: k) vs m) (.live k vs m)
  | endCatch : HandlerExit ex k vs m out →
      Step p mode (.live (.endCatch ex :: k) vs m) out
  | barrier : Step p mode (.live (.barrier :: k) vs m) (.live k vs m)
  | push : Step p mode (.live (.push v :: k) vs m) (.live k (v :: vs) m)
  | drop : Step p mode (.live (.drop :: k) vs m) (.live k vs.tail m)
  | bind : Step p mode (.live (.bind i x :: k) vs m) (declare i x k vs m)
  | initLocal : Initialization i x a k m vs t → Step p mode (.live (.initLocal i x a :: k) vs m) t
  | defaultField : Step p mode (.live (.defaultField i obj x :: k) vs m)
      (Theseus.defaultField i obj x k vs m)
  | defaults : Step p mode (.live (.defaults i obj fields :: k) vs m)
      (aggregateDefaults i obj fields k vs m)
  | endReceiver : Step p mode (.live (.endReceiver :: k) vs m) (.live k vs m.endReceiver)
  | restoreConstant : Step p mode (.live (.restoreConstant i x outer :: k) vs m)
      (Theseus.restoreConstant i x outer k vs m)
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
  | unionRead : UnionLoad i owner field k vs m t →
      Step p mode (.live (.eval (.unionRead i owner field) :: k) vs m) t
  | commitUnion : UnionCommit i target k m field vs t →
      Step p mode (.live (.commitUnion i target field :: k) vs m) t
  | resumeScalar : Scalar.Resume c k m vs out →
      Step p mode (.live (.resumeScalar c :: k) vs m) out
  | saveCall : SaveCall tree slot todo saved k m vs out →
      Step p mode (.live (.saveCall tree slot todo saved :: k) vs m) out
  | replayCalls : Step p mode (.live (.replayCalls tree order :: k) vs m)
      (.live (tree.replay (gather order vs).1 ++ k) (gather order vs).2 m)
  | convertBase : BaseConversion p i path k m vs t →
      Step p mode (.live (.baseCast i path :: k) vs m) t
  | baseInit : Step p mode (.live (.baseInit x e :: k) vs m) (initializeBase x e k vs m)
  | virtualCall : isVirtual f = true → Step p mode (.live (.invoke i f order :: k) vs m)
      (invokeVirtual p i f order k vs m)
  | invoke : isVirtual f = false → Step p mode (.live (.invoke i f order :: k) vs m)
      (Theseus.invoke p i f order k vs m)
  | pack : Step p mode (.live (.pack n :: k) vs m)
      (.live k (.list (vs.take n).reverse :: vs.drop n) m)
  | alloc : Step p mode (.live (.alloc i init :: k) vs m) (allocate i init k vs m)
  | allocateArray : ArrayBound i k m (arrayRequest i init) vs out → ExceptionEntry out t →
      Step p mode (.live (.allocateArray i init :: k) vs m) t
  | publishArray : PublishArray i a k vs m t →
      Step p mode (.live (.publishArray i a :: k) vs m) t
  | heapObject : Step p mode (.live (.heapObject i :: k) vs m) (Theseus.heapObject i k vs m)
  | free : Step p mode (.live (.free i arr :: k) vs m) (deallocate p i arr k vs m)
  | leave : Step p mode (.live (.leave :: k) vs m) (.live (cleanupCode m ++ k) vs m)
  | expire : Step p mode (.live (.expire :: k) vs m) (.live k vs m.leave)
  | field : Step p mode (.live (.field i f :: k) vs m) (readField i f k vs m)
  | evalField : FieldPlan dest x e k vs m t →
      Step p mode (.live (.evalField dest x e :: k) vs m) t
  | initField : Step p mode (.live (.initField i dest x :: k) vs m)
      (initializeField i dest x k vs m)
  | recordMember : MemberPlan i (fun a ty n =>
        .live (arrayItems i a ty n xs fill k) vs m)
        (memberDestination m dest x xs.length true) t →
      Step p mode (.live (.recordMember i dest x xs fill :: k) vs m) t
  | scalarMember : MemberPlan i (fun a ty _ => .live (scalarItems i a ty 0 xs k) vs m)
        (memberDestination m dest x xs.length false) t →
      Step p mode (.live (.scalarMember i dest x xs :: k) vs m) t
  | buildRow : Step p mode (.live (.buildRows i a j (n+1) :: k) vs m)
      (Theseus.buildRow i a j (.buildRows i a (j+1) n :: k) vs m)
  | rowsReady : Step p mode (.live (.buildRows i a j 0 :: k) vs m) (.live k vs m)
  | initRow : Step p mode (.live (.rowNext i a j (n+1) xs fill :: k) vs m)
      (Theseus.initRow i a j xs fill (.rowNext i a (j+1) n xs.tail fill :: k) vs m)
  | rowsDone : Step p mode (.live (.rowNext i a j 0 xs fill :: k) vs m) (.live k vs (m.finishRows a))
  | copyRow : Step p mode (.live (.copyRows i dst src j (n+1) ctor :: k) vs m)
      (Theseus.copyRow i dst src j ctor (.copyRows i dst src (j+1) n ctor :: k) vs m)
  | copyRowsDone : Step p mode (.live (.copyRows i dst src j 0 ctor :: k) vs m) (.live k vs (m.finishRows dst))
  | storeItem : ScalarStore i a k m vs t →
      Step p mode (.live (.storeItem i a :: k) vs m) t
  | fillTail : ScalarTail i a n (zero ty) k vs m t →
      Step p mode (.live (.fillTail i a n ty :: k) vs m) t
  | defaultArray : ScalarTail i a 0 .uninit k vs m t →
      Step p mode (.live (.defaultArray i a :: k) vs m) t
  | copyBegin : Step p mode (.live (.copyBegin i x ctor :: k) vs m)
      (Theseus.copyBegin i x ctor k vs m)
  | copyScalar : Step p mode (.live (.copyNext i dst src j (n+1) none :: k) vs m)
      (Theseus.copyScalar i dst src j (.copyNext i dst src (j+1) n none :: k) vs m)
  | copyClass : Step p mode (.live (.copyNext i dst src j (n+1) (some ctor) :: k) vs m)
      (Theseus.copyClass i dst src j ctor (.copyNext i dst src (j+1) n (some ctor) :: k) vs m)
  | copyScalarDone : Step p mode (.live (.copyNext i dst src j 0 none :: k) vs m)
      (.live k vs (m.markLive dst))
  | copyClassDone : Step p mode (.live (.copyNext i dst src j 0 (some ctor) :: k) vs m)
      (.live (.arrayNext i (.loc dst) 0 [] none :: .drop :: k) vs m)
  | startArray : CompositeStart i xs fill k (reserveComposite p i dyn xs vs m) out →
      Step p mode (.live (.startArray i dyn xs fill :: k) vs m) out
  | defaultRows : Step p mode (.live (.startRows i a n none :: k) vs m)
      (.live (.buildRows i a 0 n :: .arrayNext i (.loc a) 0 [] none :: k) vs m)
  | listRows : Step p mode (.live (.startRows i a n (some (xs, fill)) :: k) vs m)
      (.live (.buildRows i a 0 n :: .rowNext i a 0 n xs fill ::
        .arrayNext i (.loc a) 0 [] none :: k) vs m)
  | arrayDone : Step p mode (.live (.arrayNext i arr 0 xs fill :: k) vs m)
      (finishArray i arr k vs m)
  | arrayItem : Step p mode (.live (.arrayNext i arr (n+1) (e :: es) fill :: k) vs m)
      (.live (.eval e :: .attachElement i arr :: .arrayNext i arr n es fill :: k) vs m)
  | arrayFill : Step p mode (.live (.arrayNext i arr (n+1) [] (some e) :: k) vs m)
      (.live (.eval e :: .attachElement i arr :: .arrayNext i arr n [] (some e) :: k) vs m)
  | arrayMissing : Step p mode (.live (.arrayNext i arr (n+1) [] none :: k) vs m)
      (checked i (.error (.unsupported "missing record array initializer")))
  | attachElement : ElementAttachment i arr k m vs out →
      Step p mode (.live (.attachElement i arr :: k) vs m) out
  | beginCtor : LaunchCtor p i f order k vs m false t →
      Step p mode (.live (.construct i f order :: k) vs m) t
  | valueConstruct : LaunchCtor p i f [] k vs m true t →
      Step p mode (.live (.valueConstruct i f :: k) vs m) t
  | register : Step p mode (.live (.register d obj :: k) vs m)
      (.live k (obj :: vs) (m.onExit d obj))
  | destroy : AutomaticDestruction p d obj k vs m t →
      Step p mode (.live (.destroy d obj :: k) vs m) t
  | destroyMembers : Step p mode (.live (.destroyMembers obj :: k) vs m)
      (.live (((m.memberActions obj).map fun (d, sub) => Instr.destroy d sub) ++ .endObject obj :: k) vs m)
  | endObject : ObjectEnd m obj out →
      Step p mode (.live (.endObject obj :: k) vs m) (.live k vs out)
  | markExtension : Extension i k (Memory.Mark m) vs t →
      Step p mode (.live (.markExtension i :: k) vs m) t
  | commitReference : Extension i k (fun _ => Memory.MarkedPromotion m) vs t →
      Step p mode (.live (.commitReference i :: k) vs m) t
  | promote : Extension i k (Memory.Promotion m) vs t →
      Step p mode (.live (.promote i :: k) vs m) t
  | missPublication : mode = .all → MP.Permitted ⟨payload, rel, acq⟩ false out →
      Step p mode (.live (.exec (.publish i data result payload rel acq) :: k) vs m)
        (finishPublication i data result payload out k vs m)
  | scalarOrder : mode = .all → Scalar.Region p i op l r t → Scalar.Ready true t a c →
      Step p mode (.live (.eval (.binary i op l r) :: k) vs m) (Scalar.launch k vs m (a,c))
  | scalarNext : mode = .all → Scalar.Ready true (c.fill v) a d →
      Step p mode (.live (.resumeScalar c :: k) (v :: vs) m) (Scalar.launch k vs m (a,d))
  | interleave : mode = .all → callTree? (.binary i op a b) = some tree →
      xs.Perm tree.leaves.zipIdx →
      Step p mode (.live (.eval (.binary i op a b) :: k) vs m)
        (.live (scheduledCalls tree xs ++ k) vs m)
  | nestedOrder : mode = .all → callTree? (.binary i op a b) = some tree →
      nestedChains p tree = some chains → Shuffled chains schedule →
      CallPlan tree [] k vs m schedule out →
      Step p mode (.live (.eval (.binary i op a b) :: k) vs m) out
  | rightFirst : mode = .all → reversible op = true →
      Step p mode (.live (.eval (.binary i op a b) :: k) vs m)
        (.live (.eval b :: .eval a :: .binary i op true :: k) vs m)
  | callOrder : mode = .all → ArgumentOrder p f args xs →
      Step p mode (.live (.eval (.call i f args) :: k) vs m)
        (.live (callCode i f xs ++ k) vs m)
  | ctorOrder : mode = .all → f.startsWith "{}" = false → xs.Perm args.zipIdx →
      Step p mode (.live (.eval (.construct i f args) :: k) vs m)
        (.live (ctorCode i f xs ++ k) vs m)
  | onePastEq : mode = .all → (op = "==" ∨ op = "!=") → Memory.UnspecifiedEquality m x y →
      Step p mode (.live (.binary i op rev :: k) (.ptr x :: .ptr y :: vs) m)
        (.live k (boolean (op == "==") :: vs) m)

inductive Reaches (p : Program) (mode : Policy) : State → State → Prop where
  | refl : Reaches p mode s s
  | cons : Step p mode s t → Reaches p mode t u → Reaches p mode s u

/-- A derivation with an exact transition count, including administrative steps. -/
inductive Steps (p : Program) (mode : Policy) : Nat → State → State → Prop where
  | refl : Steps p mode 0 s s
  | cons : Step p mode s t → Steps p mode n t u → Steps p mode (n+1) s u

/-- CWG 2721. Every expression, including a load through the old
    address, starts in the gap between the two object lifetimes. -/
theorem placement_gap {m mid : Memory} {x : String}
    (reserve : m.changeScalar x .reuse = .ok (mid, a)) (p : Program)
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    Step p mode (.live (.eval (.place i x (some e)) :: k) vs m)
      (.live (.eval e :: .commitPlacement i x a :: k) vs mid) ∧
    mid.liveScalar? x = none ∧ mid.load (.loc a) = .error (.ub "object outside its lifetime") := by
  have gap := Memory.changeScalar_gap reserve .unit
  exact ⟨.place (.reserve (Memory.select_direct reserve)), gap.1, gap.2.2.1⟩

/-- [expr.new]/22.1, [basic.indet]/1–2. Vacuous initialization needs
    no expression evaluation. The published pointer already designates
    the new live generation. Reading it still requires a first write. -/
theorem placement_default {m mid : Memory} {x : String}
    (reserve : m.changeScalar x .reuse = .ok (mid, a)) (p : Program)
    (mode : Policy) (i : Info) (k : Code) (vs : Stack) :
    ∃ b out, Memory.IntSlot m x a b ∧
      Steps p mode 3 (.live (.eval (.place i x none) :: k) vs m)
        (.live k (.ptr a :: vs) out) ∧
      out.liveScalar? x = some (a, b.generation + 1) ∧ Memory.SlotFrame m out a ∧
      out.load (.loc a) = .error (.ub "read of indeterminate value") := by
  obtain ⟨b, out, slot, init, live, frame, _, read⟩ := Memory.default_replacement reserve
  exact ⟨b, out, slot, .cons (.placeDefault (.vacuous (Memory.select_direct reserve)))
    (.cons (.initLocal (.scalar (by simp) init)) (.cons .push .refl)), live, frame, read⟩

/-- [expr.new]/23. Only a successful store supplies the result pointer.
    No hypothesis constrains how the initializer produced its value. -/
theorem placement_publish {m out : Memory} (init : m.initScalar a v = .ok out)
    (p : Program) (mode : Policy) (i : Info) (x : String) (k : Code) (vs : Stack) :
    Steps p mode 3 (.live (.commitPlacement i x a :: k) (v :: vs) m)
      (.live k (.ptr a :: vs) out) :=
  .cons .commitPlacement (.cons (.initLocal (.scalar (by simp) init)) (.cons .push .refl))

/-- [expr.new]/25. No initializing store or result pointer on the
    exceptional path. Propagation resumes with the original exception. -/
theorem placement_unwind {m out : Memory} {x : String}
    (cancel : m.cancelPlacement x a = .ok out) (p : Program) (mode : Policy)
    (i : Info) (ex : ExceptionObject) (k : Code) (vs : Stack) :
    Steps p mode 2 (.live (.propagate ex :: .commitPlacement i x a :: k) vs m)
      (.live (.propagate ex :: k) vs out) :=
  .cons (.unwindCleanup (code := [.abortPlacement i x a]) (rest := k) rfl)
    (.cons (.abortPlacement (.cancel (Memory.cancelPlacement_iff.mpr cancel))) .refl)

/-- Row reservation for a matrix with a scalar or record leaf type.
    Relate successive stores independently of the instruction machine. -/
inductive BuiltRows (outer : Addr) : Nat → Nat → Memory → Memory → Prop where
  | done : BuiltRows outer j 0 m m
  | row : m.addRow outer j = .ok (m', child, .array t cols) →
      (∀ sub n, t ≠ .array sub n) →
      BuiltRows outer (j+1) n m' out → BuiltRows outer j (n+1) m out

/-- A rank-two object with n remaining rows needs exactly n row reservations
    and one completion step before its initializer can run. -/
theorem buildRows_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : BuiltRows outer j n m out) :
    Steps p mode (n+1) (.live (.buildRows i outer j n :: k) vs m) (.live k vs out) := by
  induction h with
  | done => exact .cons .rowsReady .refl
  | @row t _ _ _ _ _ _ _ ha ht _ ih =>
    apply Steps.cons .buildRow
    cases t <;> try exact (ht _ _ rfl).elim
    all_goals
      simp only [buildRow, ha, Bind.bind, Except.bind]
      exact ih

/-- Default initialization allocates the rows, performs no scalar stores,
    and leaves completion of the owning array as the next instruction. -/
theorem defaultRows_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : BuiltRows a 0 n m out) :
    Steps p mode (n+2) (.live (.startRows i a n none :: k) vs m)
      (.live (.arrayNext i (.loc a) 0 [] none :: k) vs out) :=
  .cons .defaultRows (buildRows_steps p mode i _ vs h)

/-- Elementwise scalar copy on memory alone. Each read observes the state
    left by the previous element. No control stack or execution fuel occurs
    in this relation. -/
inductive ScalarCopies (dst : Addr) (src : Value) : Nat → Nat → Memory → Memory → Prop where
  | done : ScalarCopies dst src j 0 m (m.markLive dst)
  | item : copySource m src j = .ok loc → m.load loc = .ok v →
      m.initItem {dst with index := j} v = .ok m' →
      ScalarCopies dst src (j+1) n m' out → ScalarCopies dst src j (n+1) m out

/-- A successful copy of n scalar elements takes exactly n item steps and
    a final transition to the continuation. It leaves the operand stack intact. -/
theorem scalarCopy_steps (p : Program) (mode : Policy) (i : Info) (k : Code) (vs : Stack)
    (h : ScalarCopies dst src j n m out) :
    Steps p mode (n+1) (.live (.copyNext i dst src j n none :: k) vs m) (.live k vs out) := by
  induction h with
  | done => exact .cons .copyScalarDone .refl
  | item hs hr hw _ ih =>
    apply Steps.cons .copyScalar
    simp only [copyScalar, hs, Bind.bind, Except.bind, hr, hw]
    exact ih

/-- The copy of a class element runs the selected constructor before
    committing that element to the destination's completed prefix. -/
theorem classCopy_pending (p : Program) (mode : Policy) (i : Info) (dst : Addr)
    (k : Code) (vs : Stack) (n : Nat) (ctor : String)
    (h : copySource m src j = .ok arg) :
    Step p mode (.live (.copyNext i dst src j (n+1) (some ctor) :: k) vs m)
      (.live (.construct i ctor [0] :: .attachElement i (.loc dst) ::
        .copyNext i dst src (j+1) n (some ctor) :: k) (arg :: vs) m) := by
  have hs := Step.copyClass (p := p) (mode := mode) (i := i) (dst := dst)
    (src := src) (j := j) (n := n) (ctor := ctor) (k := k) (vs := vs) (m := m)
  simp only [copyClass, h, Bind.bind, Except.bind] at hs
  exact hs

def OutcomeOf (p : Program) (o : Outcome) : Prop :=
  ∃ t, Reaches p .all (initial p) t ∧ Final t o

end Theseus
