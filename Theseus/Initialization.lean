import Theseus.Control

/-! Initialization of declarations, arrays and aggregate objects. -/

namespace Theseus

/-- [basic.scope.pdecl]/1, [dcl.init]/7.2–3. A declaration without an
    initializer reserves a named slot before starting any lifetime. An
    array starts with an empty prefix. No element expression is evaluated. -/
inductive DefaultDeclaration (i : Info) (x : Param) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | scalar : x.isRef = false → Memory.scalarElement x.ty = true →
      m.reserveLocal x = .ok (mid, a) →
      DefaultDeclaration i x k vs m (.live (.initLocal i x a :: k) (.uninit :: vs) mid)
  | scalarError : x.isRef = false → Memory.scalarElement x.ty = true →
      m.reserveLocal x = .error f → DefaultDeclaration i x k vs m (checked i (.error f))
  | array : x.isRef = false → x.ty = .array t n → Memory.scalarElement t = true → 0 < n →
      m.reserveLocalArray x.id t n = .ok (mid, a) →
      DefaultDeclaration i x k vs m (.live (.defaultArray i a :: k) vs mid)
  | arrayError : x.isRef = false → x.ty = .array t n → Memory.scalarElement t = true → 0 < n →
      m.reserveLocalArray x.id t n = .error f →
      DefaultDeclaration i x k vs m (checked i (.error f))
  | reference : x.isRef = true → DefaultDeclaration i x k vs m
      (checked i (.error (.unsupported "missing reference initializer")))
  | invalid : x.isRef = false → Memory.scalarElement x.ty = false →
      (∀ t n, x.ty = .array t n → Memory.scalarElement t = true → 0 < n → False) →
      DefaultDeclaration i x k vs m (checked i (.error (.unsupported "expected scalar storage")))

/-- Empty list-initialization supplies the element's zero. In contrast,
    an omitted initializer completes with indeterminate cells. Both
    completions respect the prefix already stored. -/
inductive ScalarTail (i : Info) (a : Addr) (start : Nat) (v : Value)
    (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | done : m.fillScalarTail a start v = .ok out → ScalarTail i a start v k vs m (.live k vs out)
  | error : m.fillScalarTail a start v = .error f → ScalarTail i a start v k vs m (checked i (.error f))

/-- Each initializer supplies exactly one value, to its own cell. The
    final suffix fill must be sequenced after every explicit store. -/
inductive ScalarItems (i : Info) (a : Addr) (t : Ty) : Nat → List Expr → Code → Code → Prop where
  | done : ScalarItems i a t n [] k (.fillTail i a n t :: k)
  | next {x : Expr} : ScalarItems i a t (n+1) xs k code →
      ScalarItems i a t n (x :: xs) k
        (.eval x :: .storeItem x.info {a with index := n} :: code)

/-- [dcl.init.aggr]/6. A completed clause supplies exactly one operand.
    Propagation from the clause itself never reaches this instruction.
    Store failures are reported at the clause location. -/
inductive ScalarStore (i : Info) (a : Addr) (k : Code) (m : Memory) : Stack → State → Prop where
  | done : m.initItem a v = .ok out → ScalarStore i a k m (v :: vs) (.live k vs out)
  | error : m.initItem a v = .error f → ScalarStore i a k m (v :: vs) (checked i (.error f))
  | empty : ScalarStore i a k m [] (checked i (.error (.unsupported "empty operand stack")))

/-- After reservation, record construction and row setup share
    the same complete array identity. Default scalar rows are distinct
    from a list with an implicit value-initialized tail. -/
inductive ArrayRoute (loc i : Info) (t : Ty) (n : Nat) (a : Addr)
    (k : Code) (vs : Stack) (m : Memory) : List Expr → Option Expr → State → Prop where
  | records : arrayType t = false → ArrayRoute loc i t n a k vs m xs fill
      (.live (.arrayNext i (.loc a) n xs fill :: k) vs m)
  | vacuous : arrayType t = true → (∀ name, t.arrayShape.1 ≠ .record name) →
      ArrayRoute loc i t n a k vs m [] none (.live (.startRows i a n none :: k) vs m)
  | missing : arrayType t = true → t.arrayShape.1 = .record name →
      ArrayRoute loc i t n a k vs m [] none
        (checked loc (.error (.unsupported "missing class initializer")))
  | rows : arrayType t = true → (xs ≠ [] ∨ fill ≠ none) → m.beginArray a (.array t n) = .ok m' →
      ArrayRoute loc i t n a k vs m xs fill
        (.live (.startRows i a n (some (xs, fill)) :: k) vs m')
  | failure : arrayType t = true → (xs ≠ [] ∨ fill ≠ none) → m.beginArray a (.array t n) = .error f →
      ArrayRoute loc i t n a k vs m xs fill (checked loc (.error f))

/-- N4861 [expr.new]/9. A valid zero bound still requires allocation.
    Even when a filler is present no subobject is initialized. For a
    nonempty array use the same element rules as a declaration. -/
inductive CompositeStart (i : Info) (xs : List Expr) (fill : Option Expr) (k : Code) :
    Checked (Memory × Addr × Ty × Nat × Stack) → State → Prop where
  | error : CompositeStart i xs fill k (.error f) (checked i (.error f))
  | empty : CompositeStart i xs fill k (.ok (m, a, t, 0, vs))
      (.live (.arrayNext i (.loc a) 0 [] none :: k) vs m)
  | nonempty : ArrayRoute i i t (n+1) a k vs m xs fill out →
      CompositeStart i xs fill k (.ok (m, a, t, n+1, vs)) out

/-- N4861 [dcl.init]/17.5 and [dcl.init.aggr]. Bounds are checked before
    reservation. Neither a failed reservation nor excess clauses schedule
    any element evaluation. Both initialization forms use the same loops. -/
inductive ArrayPreparation (p : Program) (x : Param) (loc : Info) (t : Ty) (n : Nat)
    (k : Code) (vs : Stack) (m : Memory) : Expr → State → Prop where
  | scalar : xs.length ≤ n → scalarReservation m x = .ok (m', a) →
      ScalarItems i a t 0 xs (.push (.loc a) :: k) code →
      ArrayPreparation p x loc t n k vs m (.initList i xs) (.live code vs m')
  | scalarError : xs.length ≤ n → scalarReservation m x = .error f →
      ArrayPreparation p x loc t n k vs m (.initList i xs) (checked loc (.error f))
  | aggregate : xs.length ≤ n → aggregateReservation p m x t n = .ok (m', a) →
      ArrayRoute loc i t n a k vs m' xs fill out →
      ArrayPreparation p x loc t n k vs m (.recordArray i xs fill) out
  | aggregateError : xs.length ≤ n → aggregateReservation p m x t n = .error f →
      ArrayPreparation p x loc t n k vs m (.recordArray i xs fill) (checked loc (.error f))
  | excess : xs.length > n → (e = .initList i xs ∨ ∃ fill, e = .recordArray i xs fill) →
      ArrayPreparation p x loc t n k vs m e
        (checked loc (.error (.unsupported "excess local array initializers")))
  | invalid : (∀ i xs, e ≠ .initList i xs) → (∀ i xs fill, e ≠ .recordArray i xs fill) →
      ArrayPreparation p x loc t n k vs m e
        (checked loc (.error (.unsupported "expected local array initializers")))

/-- The declaration and initializer must agree on the complete array type. -/
inductive LocalArray (p : Program) (x : Param) (loc : Info) (init : Expr)
    (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | ready : x.ty = .array t n → x.isRef = false → 0 < n → (init.info.ty == x.ty) = true →
      ArrayPreparation p x loc t n k vs m init out → LocalArray p x loc init k vs m out
  | mismatch : x.ty = .array t n →
      ¬(x.isRef = false ∧ 0 < n ∧ (init.info.ty == x.ty) = true) →
      LocalArray p x loc init k vs m
        (checked loc (.error (.unsupported "invalid local array initializer")))
  | invalid : (∀ t n, x.ty ≠ .array t n) → LocalArray p x loc init k vs m
      (checked loc (.error (.unsupported "expected array declaration")))

/-- The initializer's temporary scope is committed only after the array
    finishes. Its final value is then bound in the enclosing scope. -/
inductive ArrayDeclaration (p : Program) (x : Param) :
    Expr → Code → Stack → Memory → State → Prop where
  | direct {e : Expr} : (∀ i init, e ≠ .cleanup i init) →
      LocalArray p x e.info e (.drop :: k) vs m out → ArrayDeclaration p x e k vs m out
  | cleanup {m : Memory} : LocalArray p x i init
      (.promote i :: .bindOuter i {x with isRef := true} :: .leave :: k) vs m.enter out →
      ArrayDeclaration p x (.cleanup i init) k vs m out

/-- Only the outer prefix counts against the runtime bound. A row
    initializer supplies one element, regardless of its inner extent. -/
inductive ArrayRequest where
  | uninitialized (ty : Ty)
  | scalars (ty : Ty) (xs : List Expr)
  | composite (i : Info) (xs : List Expr) (fill : Option Expr)

def ArrayRequest.count : ArrayRequest → Nat
  | .uninitialized _ => 0
  | .scalars _ xs | .composite _ xs _ => xs.length

/-- Classify the typed initializer without evaluating it. The extent in
    Clang's array type can describe only the explicitly supplied prefix. -/
def arrayRequest (i : Info) (init : Option Expr) : Checked ArrayRequest := do
  let .ptr t := i.ty | throw (.unsupported "new[] must return a pointer")
  let composite := match t with | .array .. | .record _ => true | _ => false
  match init with
  | none =>
    if let .array .. := t then return .composite {i with ty := .array t 0} [] none
    if composite || t == .void then throw (.unsupported "missing element initialization")
    return .uninitialized t
  | some e =>
    let .array item _ := e.info.ty | throw (.unsupported "expected array initializer")
    unless item == t do throw (.unsupported "array element type mismatch")
    match e, composite with
    | .initList _ xs, false => return .scalars t xs
    | .recordArray ai xs fill, true => return .composite ai xs fill
    | _, _ => throw (.unsupported "array initializer shape mismatch")

/-- N4861 [expr.new]/9.6.2. The ordinary throwing allocation form raises
    a fresh exception without evaluating a single initializer. No handler
    in this subset can inspect its implementation-defined representation. -/
inductive LengthFailure (i : Info) (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | constant : m.inConstant = true →
      LengthFailure i k vs m (checked i (.error (.unsupported "throw in constant evaluation")))
  | raise : m.inConstant = false → m.newLengthException = .ok (out, obj) →
      LengthFailure i k vs m (.live (.propagate ⟨lengthExceptionTy, obj⟩ :: k) vs out)
  | error : m.inConstant = false → m.newLengthException = .error f →
      LengthFailure i k vs m (checked i (.error f))

/-- [expr.new]/22–25. A vacuously initialized array can be returned
    immediately. Otherwise the pointer is unavailable until the explicit
    prefix and implicit suffix have both finished. -/
inductive BeginAllocation (i : Info) (n : Nat) (k : Code) (vs : Stack) (m : Memory) :
    ArrayRequest → State → Prop where
  | uninitialized : m.alloc true n [] .uninit (some ty) = .ok (out, ptr) →
      BeginAllocation i n k vs m (.uninitialized ty) (.live k (ptr :: vs) out)
  | uninitializedError : m.alloc true n [] .uninit (some ty) = .error f →
      BeginAllocation i n k vs m (.uninitialized ty) (checked i (.error f))
  | scalars : m.reserveScalarArray ty n = .ok (out, a) →
      ScalarItems i a ty 0 xs (.publishArray i a :: k) code →
      BeginAllocation i n k vs m (.scalars ty xs) (.live code vs out)
  | scalarError : m.reserveScalarArray ty n = .error f →
      BeginAllocation i n k vs m (.scalars ty xs) (checked i (.error f))
  | composite : BeginAllocation i n k vs m (.composite ai xs fill)
      (.live (.startArray ai true xs fill :: k) (.num n :: vs) m)

/-- The sign test in [expr.new]/9.1 is on the operand before conversion
    to size_t. For /9.4 the prefix count includes either syntax (CWG 3011). -/
inductive ArrayBound (i : Info) (k : Code) (m : Memory) :
    Checked ArrayRequest → Stack → State → Prop where
  | malformed : ArrayBound i k m (.error f) vs (checked i (.error f))
  | empty : ArrayBound i k m (.ok req) [] (checked i (.error (.unsupported "missing array bound")))
  | noninteger : (∀ n, v ≠ .num n) → ArrayBound i k m (.ok req) (v :: vs)
      (checked i (.error (.unsupported "expected an integer array bound")))
  | negative : n < 0 → LengthFailure i k vs m t →
      ArrayBound i k m (.ok req) (.num n :: vs) t
  | excess {req : ArrayRequest} : 0 ≤ n → n.toNat < req.count → LengthFailure i k vs m t →
      ArrayBound i k m (.ok req) (.num n :: vs) t
  | valid {req : ArrayRequest} : 0 ≤ n → req.count ≤ n.toNat →
      BeginAllocation i n.toNat k vs m req t → ArrayBound i k m (.ok req) (.num n :: vs) t

inductive PublishArray (i : Info) (a : Addr) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | success : m.releaseScalarArray a = .ok out → PublishArray i a k vs m (.live k (.ptr a :: vs) out)
  | failure : m.releaseScalarArray a = .error f → PublishArray i a k vs m (checked i (.error f))

/-- N4861 [dcl.init.aggr]/2,6 and [dcl.init]/17.6.2.2. Each supplied
    clause initializes the next base or field before the next clause runs.
    The remainder is reserved for the implicit suffix. -/
inductive Elements (obj : Value) : List Param → List Expr → Code → Prop where
  | done : Elements obj fs [] []
  | next : Elements obj fs xs code →
      Elements obj (f :: fs) (x :: xs) (.evalField (some obj) f x :: code)

/-- The memory primitive reserves the destination and prepares its rows.
    It cannot inspect, evaluate or reorder any initializer. -/
structure AggregateSite where
  record : Record
  obj : Value
  setup : Code
  memory : Memory

def aggregateSite (p : Program) (i : Info) (k : Code) (m : Memory) : Checked AggregateSite := do
  let .record name := i.ty | throw (.unsupported "aggregate result type")
  let some r := p.records.find? (·.name == name) | throw (.unsupported "missing aggregate")
  let site := constructionSite k
  let (m, obj) ← m.beginRecord r.fields (some i.ty) p.records (arrayDestination site) (baseDestination site)
    (← inheritedZero m site) (← recordDestination m site)
  return ⟨r, obj, ← rowSetup i obj r.fields m, m⟩

/-- The source form selects the elaborated suffix. Only that suffix runs
    with the new receiver. Registration follows the last successful field. -/
inductive AggregateInit (i : Info) (form : AggregateForm) (xs : List Expr) (k : Code)
    (vs : Stack) : Checked AggregateSite → State → Prop where
  | error : AggregateInit i form xs k vs (.error f) (checked i (.error f))
  | excess {s : AggregateSite} : s.record.fields.length < xs.length →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "excess aggregate initializers")))
  | full {s : AggregateSite} : xs.length = s.record.fields.length →
      Elements s.obj s.record.fields xs code →
      AggregateInit i form xs k vs (.ok s) (.live
        (s.setup ++ code ++ .register (s.record.dtor.getD "") s.obj :: k) vs s.memory)
  | omitted {s : AggregateSite} : xs.length < s.record.fields.length →
      Elements s.obj s.record.fields xs code →
      s.record.aggregateTails.lookup (form, xs.length) = some tail →
      tail.map Prod.fst = s.record.fields.drop xs.length →
      AggregateInit i form xs k vs (.ok s) (.live
        (s.setup ++ code ++ .defaults i s.obj tail :: .register (s.record.dtor.getD "") s.obj :: k)
        vs s.memory)
  | missing {s : AggregateSite} : xs.length < s.record.fields.length →
      s.record.aggregateTails.lookup (form, xs.length) = none →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "missing aggregate default initializers")))
  | mismatch {s : AggregateSite} : xs.length < s.record.fields.length →
      s.record.aggregateTails.lookup (form, xs.length) = some tail →
      tail.map Prod.fst ≠ s.record.fields.drop xs.length →
      AggregateInit i form xs k vs (.ok s)
        (checked i (.error (.unsupported "incorrect aggregate default fields")))

end Theseus
