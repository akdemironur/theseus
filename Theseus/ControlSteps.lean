import Theseus.Control
import Theseus.MemoryLaws

/-! Instruction implementations and checks for the fixed machine. -/

namespace Theseus

def supportingRoutes (p : Program) (target : String) : Nat → Bool → Record → List BasePath
  | 0, _, _ => []
  | n+1, shared, r =>
    (supportingBases p target shared r).flatMap fun (edge, b) =>
      [edge] :: (supportingRoutes p target n false b).map (edge :: ·)

theorem supportingRoutes_iff :
    path ∈ supportingRoutes p target n shared r ↔ Supports p target n shared r path := by
  induction n generalizing shared r path with
  | zero => constructor <;> intro h <;> cases h
  | succ n ih =>
    rw [supportingRoutes, List.mem_flatMap]
    constructor
    · rintro ⟨⟨edge, b⟩, hb, hs⟩
      rcases List.mem_cons.mp hs with rfl | hm
      · exact .direct hb
      obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp hm
      exact .indirect hb (ih.mp ht)
    · intro hs
      cases hs with
      | direct hb => exact ⟨_, hb, .head _⟩
      | indirect hb ht => exact ⟨_, hb, .tail _ (List.mem_map.mpr ⟨_, ih.mpr ht, rfl⟩)⟩

def baseRequirements (p : Program) (m : Memory) (v : Value) (path : BasePath) : List BasePath :=
  path.zipIdx.flatMap fun ((name, shared), i) =>
    if shared then
      let pre := path.take i
      match sourceClass p m v pre with
      | some r => (supportingRoutes p name p.records.length true r).map (pre ++ ·)
      | none => []
    else []

theorem baseRequirements_iff :
    route ∈ baseRequirements p m v path ↔ RequiredBase p m v path route := by
  rw [baseRequirements, List.mem_flatMap]
  constructor
  · rintro ⟨⟨⟨name, shared⟩, i⟩, hi, hs⟩
    cases shared with
    | false => contradiction
    | true =>
      cases hr : sourceClass p m v (path.take i) with
      | none => simp [hr] at hs
      | some r =>
        simp only [hr, ite_true, List.mem_map] at hs
        obtain ⟨tail, ht, rfl⟩ := hs
        exact .via hi hr (supportingRoutes_iff.mp ht)
  · intro hr
    cases hr with
    | via hi hc ht =>
      refine ⟨_, hi, ?_⟩
      simp only [hc, ite_true, List.mem_map]
      exact ⟨_, supportingRoutes_iff.mpr ht, rfl⟩

def activeBase (m : Memory) (v : Value) (path : BasePath) : Bool :=
  ((m.baseCast path v).toOption.bind fun w => (m.recordName w).toOption).isSome

theorem activeBase_iff : activeBase m v path = true ↔ ActiveBase m v path := by
  unfold activeBase ActiveBase
  cases h : m.baseCast path v with
  | error => simp [Except.toOption]
  | ok w =>
    simp only [Except.toOption, Option.bind_some, Except.ok.injEq]
    cases hw : m.recordName w <;> simp [hw]

theorem pathsTo_self (p : Program) (m : Memory) (n : Nat) (v : Value)
    (h : (v == v) = true) : pathsTo p m v (n+1) v = [[v]] := by
  simp [pathsTo, h]

theorem module_init_order (link : ModuleLink) :
    (moduleCode link).drop (link.interfaceGlobals.length + link.importerGlobals.length) =
    [.initUnit link.interfaceGlobals, .initUnit link.importerGlobals] := by
  simp [moduleCode, List.map_append, List.drop_append]

/-- [dcl.init]/7. No user code intervenes between the reservation
    and vacuous completion of a scalar or a row of scalar cells. -/
def uninitialized (i : Info) (x : Param) (k : Code) (vs : Stack) (m : Memory) : State :=
  if x.isRef then checked i (.error (.unsupported "missing reference initializer"))
  else if Memory.scalarElement x.ty then
    match m.reserveLocal x with
    | .error f => checked i (.error f)
    | .ok (mid, a) => .live (.initLocal i x a :: k) (.uninit :: vs) mid
  else
    match localScalarArray x.ty with
    | none => checked i (.error (.unsupported "expected scalar storage"))
    | some (t, n) =>
      match m.reserveLocalArray x.id t n with
      | .error f => checked i (.error f)
      | .ok (mid, a) => .live (.defaultArray i a :: k) vs mid

theorem jump_preserves_handlers (j : Jump) (hs : Handlers) (saved : Stack) (k : Code) :
    unwind j (.leave :: .handler hs saved :: k) =
      .leave :: .jump j :: .handler hs saved :: k := rfl

/-- References bind after evaluation. An object declaration instead reserves
    a destination before entering its initializer. Built-in arrays carry
    their element loop in a separate instruction. -/
def referenceCode (x : Param) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i a =>
    .live (.eval a :: .commitReference i :: .bindOuter i x :: .leave :: k) vs m.enter
  | _ => .live (.eval e :: .bind e.info x :: k) vs m

def startLocal (x : Param) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  if x.isRef then referenceCode x e k vs m
  else if arrayType x.ty then .live (.exec (.arrayDecl x e) :: k) vs m
  else match e with
    | .cleanup i init =>
      match m.enter.reserveLocal x with
      | .error f => checked i (.error f)
      | .ok (m', a) =>
        .live (.eval init :: .initLocal i x a :: .push (.loc a) :: .promote i ::
          .bindOuter i {x with isRef := true} :: .leave :: k) vs m'
    | _ =>
      match m.reserveLocal x with
      | .error f => checked e.info (.error f)
      | .ok (m', a) => .live (.eval e :: .initLocal e.info x a :: k) vs m'

/-- A class initializer returns its already constructed result object. A
    scalar initializer supplies the value that starts the object's lifetime. -/
def finishLocal (i : Info) (x : Param) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    if let .record _ := x.ty then
      unless v == .loc a && m.phaseAt a.block == some .live do
        throw (.unsupported "initializer did not construct the named result object")
      return .live k rest m
    return .live k rest (← m.initScalar a v)

def convertBase (p : Program) (i : Info) (path : List (String × Bool)) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match vs with
  | [] => checked i (.error (.unsupported "empty operand stack"))
  | v :: rest =>
    match m.baseCast path v with
    | .error f => checked i (.error f)
    | .ok target =>
      if (baseRequirements p m v path).all (activeBase m v) then .live k (target :: rest) m
      else checked i (.error (.ub "base conversion through an object outside its lifetime"))

/-- A mem-initializer is a full-expression. Transfer ownership of its result
    before destroying argument temporaries, even for an elided construction. -/
def evalField (dest : Option Value) (field : Param) (e : Expr) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i a => startField i dest field a (.leave :: k) vs m.enter
  | _ => startField e.info dest field e k vs m

/-- An array of rows needs a structural pass before any initializer.
    Vacuous default initialization of scalar rows performs no stores. -/
def routeArray (loc i : Info) (t : Ty) (n : Nat) (a : Addr)
    (xs : List Expr) (fill : Option Expr) (k : Code) (vs : Stack) (m : Memory) : State :=
  if arrayType t then
    if xs.isEmpty && fill.isNone then
      match t.arrayShape.1 with
      | .record _ => checked loc (.error (.unsupported "missing class initializer"))
      | _ => .live (.startRows i a n none :: k) vs m
    else
      match m.beginArray a (.array t n) with
      | .error f => checked loc (.error f)
      | .ok m' => .live (.startRows i a n (some (xs, fill)) :: k) vs m'
  else .live (.arrayNext i (.loc a) n xs fill :: k) vs m

def prepareArray (p : Program) (x : Param) (loc : Info) (t : Ty) (n : Nat)
    (k : Code) (vs : Stack) (m : Memory) : Expr → State
  | .initList i xs =>
    if xs.length > n then checked loc (.error (.unsupported "excess local array initializers"))
    else match scalarReservation m x with
    | .error f => checked loc (.error f)
    | .ok (m', a) => .live (scalarItems i a t 0 xs (.push (.loc a) :: k)) vs m'
  | .recordArray i xs fill =>
    if xs.length > n then checked loc (.error (.unsupported "excess local array initializers"))
    else match aggregateReservation p m x t n with
    | .error f => checked loc (.error f)
    | .ok (m', a) => routeArray loc i t n a xs fill k vs m'
  | _ => checked loc (.error (.unsupported "expected local array initializers"))

def localArray (p : Program) (x : Param) (loc : Info) (init : Expr)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  match x.ty with
  | .array t n =>
    if !x.isRef && n > 0 && init.info.ty == x.ty then
      prepareArray p x loc t n k vs m init
    else checked loc (.error (.unsupported "invalid local array initializer"))
  | _ => checked loc (.error (.unsupported "expected array declaration"))

/-- [basic.scope.pdecl], [dcl.init]/17.5 and [dcl.init.aggr]. Bind the
    array before evaluating any clause. An initializer scope transfers
    the result to the enclosing scope before destroying temporaries. -/
def declareArray (p : Program) (x : Param) (e : Expr) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match e with
  | .cleanup i init => localArray p x i init
      (.promote i :: .bindOuter i { x with isRef := true } :: .leave :: k) vs m.enter
  | _ => localArray p x e.info e (.drop :: k) vs m

def storeItem (i : Info) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    return .live k rest (← m.initItem a v)

def finishTail (i : Info) (a : Addr) (n : Nat) (v : Value)
    (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.fillScalarTail a n v with
  | .error f => checked i (.error f)
  | .ok out => .live k vs out

/-- An empty array has no rows to build or elements to initialize.
    Keep the completion step, which checks the prefix and releases
    dynamic storage from the lexical cleanup stack. -/
def startArray (i : Info) (xs : List Expr) (fill : Option Expr) (k : Code) :
    Checked (Memory × Addr × Ty × Nat × Stack) → State
  | .error f => checked i (.error f)
  | .ok (m, a, _, 0, vs) => .live (.arrayNext i (.loc a) 0 [] none :: k) vs m
  | .ok (m, a, t, n+1, vs) => routeArray i i t (n+1) a xs fill k vs m

def attachElement (i : Info) (arr : Value) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (v, rest) ← pop vs
    return .live k rest (← m.attachElement arr v)

theorem bound_result_site (i : Info) (k : Code) :
    constructionSite (.cast i "CXXBindTemporaryExpr" :: k) = constructionSite k := by
  simp [constructionSite]

theorem zero_array_destination (m : Memory) (i : Info) (arr : Value) (k : Code) :
    inheritedZero m (.attachElement i arr :: k) = m.preZeroed arr := rfl

theorem zero_reference_independent (m : Memory) (i : Info) (owner : Option Value)
    (x : Param) (k : Code) (ref : x.isRef = true) :
    inheritedZero m (.initField i owner x :: k) = .ok false := by
  simp [inheritedZero, ref]
  rfl

theorem trivialFields_bound (i : Info) (obj : Value) (fields : List Param) :
    (trivialFields i obj fields).length ≤ fields.length := by
  exact List.length_filterMap_le _ _

/-- The named site keeps all unrelated scopes and bindings. A successful
    handoff transfers only the reserved slot and schedules no cleanup yet. -/
theorem returnStorage_named (m : Memory) (expr body params caller : Scope)
    (rest : List Scope) (i : Info) (x name : String) (a : Addr) (k : Code)
    (scopes : m.scopes = expr :: body :: params :: caller :: rest)
    (owned : a.block ∈ caller.owned) :
    returnStorage m (.initLocal i ⟨x, .record name, false⟩ a :: k) =
      .ok ({m with scopes := {expr with owned := a.block :: expr.owned} :: body ::
        params :: {caller with owned := caller.owned.erase a.block} :: rest}, some a) := by
  simp [returnStorage, scopes, constructionSite, owned, pure, Except.pure]

def memberCode (obj : Value) (m : Memory) : Code :=
  (m.memberActions obj).map (fun (d, sub) => .destroy d sub) ++ [.endObject obj]

def promoteObject (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  checked i do
    let (obj, _) ← pop vs
    return .live k vs (← m.promote obj)

end Theseus
