import Theseus.Aggregate
import Theseus.CallChains
import Theseus.ClassPlacement
import Theseus.Concurrency
import Theseus.DefaultDeclaration
import Theseus.ExceptionSearch
import Theseus.Extension
import Theseus.NewArray
import Theseus.Placement
import Theseus.Rollback
import Theseus.ScalarMachine
import Theseus.UnionData
import Theseus.Semantics

namespace Theseus

abbrev Transition := String × State

def selectCode (i : Info) (yes no k : Code) (vs : Stack) (m : Memory) : State :=
  match vs with
  | [] => checked i (.error (.unsupported "empty operand stack"))
  | v :: rest =>
    match truth v with
    | .ok b => .live ((if b then yes else no) ++ k) rest m
    | .error f => checked i (.error f)

def binaryCode (i : Info) (op : String) (a b : Expr) : Code :=
  if op = "&&" then [.eval a, .choose i [.eval b] [.push (.num 0)]]
  else if op = "||" then [.eval a, .choose i [.push (.num 1)] [.eval b]]
  else if isAssign op then [.eval b, .eval a, .binary i op true]
  else ordinaryCode i op a b

def applyBinary (i : Info) (op : String) (rev : Bool) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match vs with
  | x :: y :: rest =>
    let (a, b) := operands rev x y
    match binaryOp m i.ty op a b with
    | .ok (m', v) => .live k (v :: rest) m'
    | .error f => checked i (.error f)
  | _ => invalid "missing operands"

def execStmt (program : Program) (s : Stmt) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match s with
  | .skip => ("skip", .live k vs m)
  | .seq ss => ("seq", .live (ss.map Instr.exec ++ k) vs m)
  | .block ss => ("block", .live (ss.map Instr.exec ++ .leave :: k) vs m.enter)
  | .decl p e => ("decl", startLocal p e k vs m)
  | .uninit i x => ("uninit", uninitialized i x k vs m)
  | .arrayDecl x e => ("arrayDecl", declareArray program x e k vs m)
  | .unionDecl i x fields init => ("unionDecl", declareUnion i x fields init k vs m)
  | .unionAssign i owner field rhs =>
    ("unionAssign", planUnion i (.named owner) k vs m (some (field, rhs)))
  | .constDecl x e =>
    ("constDecl", .live (.exec (.decl x e) :: .restoreConstant e.info x m :: k) vs m.constantContext)
  | .fieldDefault i x => ("fieldDefault", .live (.defaultField i none x :: k) vs m)
  | .fieldInit p e => ("fieldInit", .live (setupField p e :: k) vs m)
  | .arrayCopy i x src ctor =>
    ("arrayCopy", .live (.eval src :: .copyBegin i x ctor :: k) vs m)
  | .eval e => ("discard", .live (.eval e :: .drop :: k) vs m)
  | .ret none => ("retVoid", .live (.jump .ret :: k) (.unit :: vs) m)
  | .ret (some e) => ("ret", .live (.eval e :: .jump .ret :: k) vs m)
  | .branch t a b =>
    ("branch", .live (.eval t :: .choose t.info [.exec a] [.exec b] :: k) vs m)
  | .loop t b inc first =>
    let code := if first then loopTest t b inc else loopBody t b inc
    ("loop", .live (code ++ k) vs m)
  | .arrayFor x a b => ("arrayFor", .live (.eval a :: .rangeBegin a.info x b :: k) vs m)
  | .publish i data result payload rel acq =>
    let out := MP.eval ⟨payload, rel, acq⟩ true
    ("publish", finishPublication i data result payload out k vs m)
  | .attempt b hs => ("attempt", .live (.exec b :: .handler hs vs :: k) vs m)
  | .brk => ("brk", .live (unwind .brk k) vs m)
  | .cont => ("cont", .live (unwind .cont k) vs m)

def evalExpr (p : Program) (e : Expr) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match e with
  | .lit i n => ("lit", .live k (literal i n :: vs) m)
  | .fpLit i decimal => ("fpLit", readFloat i decimal k vs m)
  | .isConstant _ => ("isConstant", .live k (boolean m.inConstant :: vs) m)
  | .specialization i fn args => ("specialization", .live (.eval (.call i fn args) :: k) vs m)
  | .var i x => ("var", readVar i x k vs m)
  | .cast i c a => ("cast", .live (.eval a :: .cast i c :: k) vs m)
  | .baseCast i path a => ("baseCast", .live (.eval a :: .baseCast i path :: k) vs m)
  | .unary i op post a => ("unary", .live (.eval a :: .unary i op post :: k) vs m)
  | .binary i op a b => ("binary", .live (binaryCode i op a b ++ k) vs m)
  | .cond i t a b =>
    ("cond", .live (.eval t :: .choose i [.eval a] [.eval b] :: k) vs m)
  | .call i f args => ("call", .live (callCode i f args.zipIdx ++ k) vs m)
  | .initList _ xs => ("initList", .live (xs.map Instr.eval ++ .pack xs.length :: k) vs m)
  | .arrayAt i a ix => ("arrayAt", .live (.eval a :: .eval ix :: .arrayAt i a.info.ty :: k) vs m)
  | .recordArray i xs fill => ("recordArray", .live (.startArray i false xs fill :: k) vs m)
  | .unionRead i owner field => ("unionRead", loadUnion i owner field k vs m)
  | .place i x none => ("placeDefault", placementCode i x none k vs m)
  | .place i x (some e) => ("place", placementCode i x (some e) k vs m)
  | .placeClass i x name e => ("placeClass", classPlacement p i m x name e k vs)
  | .endClass i x name => ("endClass", selectClass p i m x name (explicitDestruction p i m k vs))
  | .endInt i id => ("endInt", endIntCode i k vs (m.changeSelected id .destroy))
  | .newObj i none x => ("newObj", .live (newObjectCode i x ++ k) vs m)
  | .newObj i (some n) x => ("newArray", .live (.eval n :: .allocateArray i x :: k) vs m)
  | .deleteObj i arr a => ("deleteObj", .live (.eval a :: .free i arr :: k) vs m)
  | .member i a f => ("member", .live (.eval a :: .field i f :: k) vs m)
  | .aggregate i form xs => ("aggregate", assembleAggregate i form xs k vs (aggregateSite p i k m))
  | .construct i f args => ("construct", .live (ctorCode i f args.zipIdx ++ k) vs m)
  | .raise i (some e) => ("raise", .live (.eval e :: .throwValue i e.info.ty :: k) vs m)
  | .raise _ none => ("rethrow", enterUnwind (rethrow k vs m))
  | .extended i e =>
    ("extended", .live (.eval e :: .cast i "MaterializeTemporaryExpr" :: .markExtension i :: k) vs m)
  | .cleanup _ a => ("cleanup", .live (.eval a :: .leave :: k) vs m.enter)

def resolveMember (i : Info) (start : Addr → Ty → Nat → State) :
    Checked (Addr × Ty × Nat) → State
  | .error f => checked i (.error f)
  | .ok (a, ty, n) => start a ty n

def dispatch (p : Program) (cmd : Instr) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match cmd with
  | .initModule link => ("initModule", .live (moduleCode link ++ k) vs m)
  | .initUnit gs => ("initUnit", .live (gs.filterMap dynamicInit ++ k) vs m)
  | .arrayAt i ty => ("arrayIndex", arrayAt i ty k vs m)
  | .rangeBegin i x b => ("rangeBegin", rangeBegin i x b k vs m)
  | .rangeNext _ _ _ _ _ 0 => ("rangeDone", .live k vs m)
  | .rangeNext i x b arr index (n+1) => ("rangeItem", rangeItem i x b arr index n k vs m)
  | .exec s => execStmt p s k vs m
  | .eval e => evalExpr p e k vs m
  | .barrier => ("barrier", .live k vs m)
  | .throwValue i ty => ("throwValue", enterUnwind (throwException i ty k vs m))
  | .propagate ex =>
    match nextUnwind ex k with
    | .cleanup todo rest => ("unwindCleanup", .live (todo ++ .propagate ex :: rest) vs m)
    | .handle x body rest saved => ("catchException", catchException ex x body rest saved m)
    | .stop reason => ("terminate", .final (.terminated reason))
  | .handler .. => ("handler", .live k vs m)
  | .endCatch ex => ("endCatch", releaseException ex k vs m)
  | .push v => ("push", .live k (v :: vs) m)
  | .drop => ("drop", .live k vs.tail m)
  | .bind i x => ("bind", declare i x k vs m)
  | .initLocal i x a => ("initLocal", finishLocal i x a k vs m)
  | .commitPlacement i x a =>
    ("commitPlacement", .live (.initLocal i ⟨x, .int, false⟩ a :: .push (.ptr a) :: k) vs m)
  | .commitClass i key => ("commitClass", applyClass p i m key .publish fun out => .live k (.ptr key.addr :: vs) out)
  | .retireClass i key => ("retireClass", retireClass p i m key k vs)
  | .finishClass i key => ("finishClass", applyClass p i m key (.retire i.atLoc) fun out => .live k vs out)
  | .abortPlacement i x a => ("abortPlacement", abortPlacement i x a k vs m)
  | .defaultField i obj x => ("defaultField", defaultField i obj x k vs m)
  | .defaults i obj fields => ("defaults", aggregateDefaults i obj fields k vs m)
  | .endReceiver => ("endReceiver", .live k vs m.endReceiver)
  | .restoreConstant i x outer => ("restoreConstant", restoreConstant i x outer k vs m)
  | .bindOuter i x => ("bindOuter", declareOuter i x k vs m)
  | .choose i yes no => ("choose", selectCode i yes no k vs m)
  | .again t b inc => ("again", .live (.exec inc :: (loopTest t b inc ++ k)) vs m)
  | .jump j => ("jump", .live (unwind j k) vs m)
  | .endCall f t => ("fall", fallthrough f t k vs m)
  | .cast i c => ("convert", applyCast i c k vs m)
  | .unary i op post => ("applyUnary", applyUnary i op post k vs m)
  | .binary i op rev => ("applyBinary", applyBinary i op rev k vs m)
  | .commitUnion i target field => ("commitUnion", commitUnion i target k m field vs)
  | .resumeScalar c => ("resumeScalar", Scalar.resume c k m vs)
  | .saveCall tree slot todo saved => ("saveCall", saveCall tree slot todo saved k m vs)
  | .replayCalls tree order =>
    let (values, rest) := gather order vs
    ("replayCalls", .live (tree.replay values ++ k) rest m)
  | .baseCast i path => ("convertBase", convertBase p i path k vs m)
  | .baseInit x e => ("baseInit", initializeBase x e k vs m)
  | .invoke i name order =>
    if isVirtual name then ("virtualCall", invokeVirtual p i name order k vs m)
    else ("invoke", invoke p i name order k vs m)
  | .pack n => ("pack", .live k (.list (vs.take n).reverse :: vs.drop n) m)
  | .alloc i init => ("alloc", allocate i init k vs m)
  | .allocateArray i init => ("allocateArray", enterUnwind (allocateArray i k m (arrayRequest i init) vs))
  | .publishArray i a => ("publishArray", publishArray i a k vs m)
  | .heapObject i => ("heapObject", heapObject i k vs m)
  | .free i arr => ("free", deallocate p i arr k vs m)
  | .leave => ("leave", .live (cleanupCode m ++ k) vs m)
  | .expire => ("expire", .live k vs m.leave)
  | .field i f => ("field", readField i f k vs m)
  | .evalField dest x e => ("evalField", evalField dest x e k vs m)
  | .initField i dest x => ("initField", initializeField i dest x k vs m)
  | .recordMember i dest x xs fill =>
    ("recordMember", resolveMember i (fun a ty n =>
      .live (arrayItems i a ty n xs fill k) vs m)
        (memberDestination m dest x xs.length true))
  | .scalarMember i dest x xs =>
    ("scalarMember", resolveMember i (fun a ty _ => .live (scalarItems i a ty 0 xs k) vs m)
      (memberDestination m dest x xs.length false))
  | .buildRows i a j (n+1) =>
    ("buildRow", buildRow i a j (.buildRows i a (j+1) n :: k) vs m)
  | .buildRows _ _ _ 0 => ("rowsReady", .live k vs m)
  | .rowNext i a j (n+1) xs fill =>
    ("initRow", initRow i a j xs fill (.rowNext i a (j+1) n xs.tail fill :: k) vs m)
  | .rowNext _ a _ 0 _ _ => ("rowsDone", .live k vs (m.finishRows a))
  | .copyRows i dst src j (n+1) ctor =>
    ("copyRow", copyRow i dst src j ctor (.copyRows i dst src (j+1) n ctor :: k) vs m)
  | .copyRows _ dst _ _ 0 _ => ("copyRowsDone", .live k vs (m.finishRows dst))
  | .storeItem i a => ("storeItem", storeItem i a k vs m)
  | .fillTail i a n ty => ("fillTail", finishTail i a n (zero ty) k vs m)
  | .defaultArray i a => ("defaultArray", finishTail i a 0 .uninit k vs m)
  | .copyBegin i x ctor => ("copyBegin", copyBegin i x ctor k vs m)
  | .copyNext _ dst _ _ 0 none => ("copyScalarDone", .live k vs (m.markLive dst))
  | .copyNext i dst _ _ 0 (some _) =>
    ("copyClassDone", .live (.arrayNext i (.loc dst) 0 [] none :: .drop :: k) vs m)
  | .copyNext i dst src j (n+1) none =>
    ("copyScalar", copyScalar i dst src j (.copyNext i dst src (j+1) n none :: k) vs m)
  | .copyNext i dst src j (n+1) (some ctor) =>
    ("copyClass", copyClass i dst src j ctor (.copyNext i dst src (j+1) n (some ctor) :: k) vs m)
  | .startArray i dyn xs fill =>
    ("startArray", startArray i xs fill k (reserveComposite p i dyn xs vs m))
  | .startRows i a n none =>
    ("defaultRows", .live (.buildRows i a 0 n :: .arrayNext i (.loc a) 0 [] none :: k) vs m)
  | .startRows i a n (some (xs, fill)) =>
    ("listRows", .live (.buildRows i a 0 n :: .rowNext i a 0 n xs fill ::
      .arrayNext i (.loc a) 0 [] none :: k) vs m)
  | .arrayNext i arr 0 _ _ => ("arrayDone", finishArray i arr k vs m)
  | .arrayNext i arr (n+1) (e :: es) fill =>
    ("arrayItem", .live (.eval e :: .attachElement i arr :: .arrayNext i arr n es fill :: k) vs m)
  | .arrayNext i arr (n+1) [] (some e) =>
    ("arrayFill", .live (.eval e :: .attachElement i arr :: .arrayNext i arr n [] (some e) :: k) vs m)
  | .arrayNext i _ (_+1) [] none =>
    ("arrayMissing", checked i (.error (.unsupported "missing record array initializer")))
  | .attachElement i arr => ("attachElement", attachElement i arr k vs m)
  | .construct i f order => ("beginCtor", launchCtor p i f order k vs m false)
  | .valueConstruct i f => ("valueConstruct", launchCtor p i f [] k vs m true)
  | .register d obj => ("register", .live k (obj :: vs) (m.onExit d obj))
  | .destroy d obj => ("destroy", autoDestroy p d obj k vs m)
  | .destroyMembers obj => ("destroyMembers", .live (memberCode obj m ++ k) vs m)
  | .endObject obj => ("endObject", .live k vs (m.finishDestruction obj))
  | .markExtension i => ("markExtension", extendScope i k m.markExtension vs)
  | .commitReference i => ("commitReference", extendScope i k (fun _ => m.commitMarked) vs)
  | .promote i => ("promote", promoteObject i k vs m)

def step (p : Program) : State → Option Transition
  | .final _ => none
  | .live [] vs _ => some ("finish", finish vs)
  | .live (cmd :: k) vs m => some (dispatch p cmd k vs m)

theorem plan_iff : BinaryPlan i a b op plan ↔ binaryCode i op a b = plan := by
  constructor
  · intro h
    cases h <;> simp_all [binaryCode]
  · rintro rfl
    unfold binaryCode
    split
    · subst op; exact .conjunction
    split
    · subst op; exact .disjunction
    split
    · apply BinaryPlan.assignment <;> assumption
    · apply BinaryPlan.ordinary <;> simp_all

theorem select_iff : Select i a b k m vs t ↔ selectCode i a b k vs m = t := by
  constructor
  · intro h
    cases h <;> simp_all [selectCode]
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons x xs =>
      cases h : truth x with
      | error f => simp only [selectCode, h]; exact .error h
      | ok v =>
        cases v
        · simp only [selectCode, h]; exact .negative h
        · simp only [selectCode, h]; exact .positive h

theorem binary_iff :
    BinaryResult i op rev k m vs t ↔ applyBinary i op rev k vs m = t := by
  constructor
  · intro h
    cases h <;> simp_all [applyBinary]
  · rintro rfl
    match vs with
    | [] => exact .empty
    | [_] => exact .single
    | x :: y :: rest =>
      obtain ⟨a, b, hab⟩ : ∃ a b, operands rev x y = (a, b) := ⟨_, _, rfl⟩
      cases h : binaryOp m i.ty op a b with
      | error f => simp only [applyBinary, hab, h]; exact .error hab h
      | ok r => cases r; simp only [applyBinary, hab, h]; exact .ok hab h

theorem fieldPlan_iff :
    FieldPlan dest x e k vs m t ↔ evalField dest x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | temporary => rfl
    | direct h => cases e <;> first | rfl | exact False.elim (h _ _ rfl)
  · rintro rfl
    cases e <;> first | exact .temporary | apply FieldPlan.direct; intro _ _ h; cases h

theorem memberPlan_iff :
    MemberPlan i start result t ↔ resolveMember i start result = t := by
  constructor
  · intro h; cases h <;> rfl
  · rintro rfl
    rcases result with f | ⟨a, ty, n⟩
    · exact .error
    · exact .ready

theorem declaration_iff :
    Declaration x k vs m e t ↔ startLocal x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | reference hr h => simpa [startLocal, hr] using referencePlan_iff.mp h
    | array hr ha => simp [startLocal, hr, ha]
    | temporary hr ha h | tempFailure hr ha h => simp [startLocal, hr, ha, h]
    | direct hr ha hn h | failure hr ha hn h =>
      cases e <;> first | exact False.elim (hn _ _ rfl) | simp [startLocal, hr, ha, h]
  · rintro rfl
    cases hr : x.isRef
    case true => simp only [startLocal, hr, ite_true]; exact .reference hr (referencePlan_iff.mpr rfl)
    cases ha : arrayType x.ty
    case true => simp only [startLocal, hr, ha, Bool.false_eq_true, ite_false, ite_true]; exact .array hr ha
    simp only [startLocal, hr, ha, Bool.false_eq_true, ite_false]
    by_cases hc : ∃ i init, e = .cleanup i init
    · obtain ⟨i, init, rfl⟩ := hc
      cases h : m.enter.reserveLocal x with
      | error => exact .tempFailure hr ha h
      | ok result => cases result; exact .temporary hr ha h
    · have hn : ∀ i a, e ≠ .cleanup i a := fun i a he => hc ⟨i, a, he⟩
      split
      · exact False.elim (hn _ _ rfl)
      cases h : m.reserveLocal x with
      | error => exact .failure hr ha hn h
      | ok result => cases result; exact .direct hr ha hn h

theorem initialization_iff :
    Initialization i x a k m vs t ↔ finishLocal i x a k vs m = t := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | constructed ht hv | wrongObject ht hv =>
      simp only [finishLocal, pop, Bind.bind, Except.bind, ht, hv] <;> rfl
    | scalar hn h | failure hn h =>
      cases ht : x.ty <;> first | exact False.elim (hn _ ht) |
        simp only [finishLocal, pop, Bind.bind, Except.bind, ht, h] <;> rfl
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v rest =>
      simp only [finishLocal, pop, Bind.bind, Except.bind]
      split
      · rename_i name ht
        cases hv : (v == .loc a && m.phaseAt a.block == some .live)
        · exact .wrongObject ht hv
        · exact .constructed ht hv
      · rename_i ht
        cases h : m.initScalar a v with
        | error => exact .failure ht h
        | ok => exact .scalar ht h

theorem baseConversion_iff :
    BaseConversion p i path k m vs t ↔ convertBase p i path k vs m = t := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | failure he => simp [convertBase, he]
    | ok he ha =>
      simp only [convertBase, he]
      split
      · rfl
      · rename_i hn
        exact (hn (List.all_eq_true.mpr fun route hr => activeBase_iff.mpr (ha route (baseRequirements_iff.mp hr)))).elim
    | inactive he hr hn =>
      simp only [convertBase, he]
      split
      · rename_i ha
        exact (hn (activeBase_iff.mp (List.all_eq_true.mp ha _ (baseRequirements_iff.mpr hr)))).elim
      · rfl
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v vs =>
      cases he : m.baseCast path v with
      | error => simp only [convertBase, he]; exact .failure he
      | ok target =>
        simp only [convertBase, he]
        split
        · rename_i ha
          exact .ok he fun route hr => activeBase_iff.mp (List.all_eq_true.mp ha route (baseRequirements_iff.mpr hr))
        · rename_i hn
          simp only [List.all_eq_true, activeBase_iff, Classical.not_forall] at hn
          obtain ⟨_, hr, hf⟩ := hn
          exact .inactive he (baseRequirements_iff.mp hr) hf

theorem objectEnd_iff : ObjectEnd m obj out ↔ m.finishDestruction obj = out := by
  constructor
  · intro h
    cases h with
    | nested hb hm => simp [Memory.finishDestruction, hb, hm]
    | release hc =>
      cases obj <;> try rfl
      case loc a =>
        rcases hb : m.blocks[a.block]? with _ | (_ | b)
        · simp [Memory.finishDestruction, hb]
        · simp [Memory.finishDestruction, hb]
        · simp [Memory.finishDestruction, hb, hc a b rfl hb]
  · rintro rfl
    cases obj <;> try exact .release (by simp)
    case loc a =>
      rcases hb : m.blocks[a.block]? with _ | (_ | b)
      · simp only [Memory.finishDestruction, hb]; exact .release (by rintro _ _ h; cases h; simp [hb])
      · simp only [Memory.finishDestruction, hb]; exact .release (by rintro _ _ h; cases h; simp [hb])
      · by_cases hm : b.storage = .member
        · simp only [Memory.finishDestruction, hb]; rw [ite_eq_left hm]; exact .nested hb hm
        · simp only [Memory.finishDestruction, hb, hm, ite_false]
          refine .release ?_
          rintro _ _ h h'
          cases h
          rw [hb] at h'
          cases h'
          exact hm

private theorem dispatch_sound :
    Step p mode (.live (cmd :: k) vs m) (dispatch p cmd k vs m).2 := by
  cases cmd
  case exec s =>
    cases s
    case unionDecl => exact .unionDecl (unionDeclaration_iff.mpr rfl)
    case unionAssign => exact .unionAssign (unionPlan_iff.mpr rfl)
    case arrayDecl => exact .arrayDecl (arrayDeclaration_iff.mpr rfl)
    case decl => exact .decl (declaration_iff.mpr rfl)
    case uninit => exact .uninit (defaultDeclaration_iff.mpr rfl)
    case publish => exact .publish (MP.eval_sound _ true)
    case ret e => cases e <;> constructor!
    all_goals constructor
  case eval e =>
    cases e
    case raise val =>
      cases val with
      | none => exact .rethrow (exceptionEntry_iff.mpr rfl)
      | some => exact .raise
    case newObj _ n _ => cases n <;> constructor!
    case aggregate => exact .aggregate (aggregateInit_iff.mpr rfl)
    case unionRead => exact .unionRead (unionLoad_iff.mpr rfl)
    case place _ _ init =>
      cases init with
      | none => exact .placeDefault (placement_iff.mpr rfl)
      | some => exact .place (placement_iff.mpr rfl)
    case placeClass => exact .placeClass (classPlacement_iff.mpr rfl)
    case endClass => exact .endClass (endClass_iff.mpr rfl)
    case endInt => exact .endInt (Memory.selectedTransition_iff.mpr rfl)
    case binary => exact .binary (plan_iff.mpr rfl)
    all_goals constructor!
  case storeItem => exact .storeItem (scalarStore_iff.mpr rfl)
  case fillTail => exact .fillTail (scalarTail_iff.mpr rfl)
  case defaultArray => exact .defaultArray (scalarTail_iff.mpr rfl)
  case allocateArray => exact .allocateArray (arrayBound_iff.mpr rfl) (exceptionEntry_iff.mpr rfl)
  case publishArray => exact .publishArray (publishArray_iff.mpr rfl)
  case rangeNext i x b arr index n => cases n <;> constructor!
  case commitClass => exact .commitClass (classUpdate_iff.mpr rfl)
  case retireClass => exact .retireClass (classRetirement_iff.mpr rfl)
  case finishClass => exact .finishClass (classUpdate_iff.mpr rfl)
  case construct => exact .beginCtor (launchCtor_iff.mpr rfl)
  case valueConstruct => exact .valueConstruct (launchCtor_iff.mpr rfl)
  case destroy => exact .destroy (autoDestroy_iff.mpr rfl)
  case abortPlacement => exact .abortPlacement (placementAbort_iff.mpr rfl)
  case attachElement => exact .attachElement (elementAttachment_iff.mpr rfl)
  case startArray => exact .startArray (compositeStart_iff.mpr rfl)
  case startRows i a n init => rcases init with _ | ⟨xs, fill⟩ <;> constructor!
  case buildRows i a j n => cases n <;> constructor!
  case rowNext i a j n xs fill => cases n <;> constructor!
  case copyRows i dst src j n ctor => cases n <;> constructor!
  case copyNext i dst src index n ctor => cases n <;> cases ctor <;> constructor!
  case invoke i f order =>
    cases h : isVirtual f <;> simp only [dispatch, h, Bool.false_eq_true, ite_true, ite_false]
    · exact .invoke h
    · exact .virtualCall h
  case propagate ex =>
    simp only [dispatch]
    cases h : nextUnwind ex k with
    | cleanup => exact .unwindCleanup h
    | handle => exact .catchException h
    | stop => exact .terminate h
  case arrayNext i arr n xs fill =>
    cases n with
    | zero => exact .arrayDone
    | succ n =>
      cases xs with
      | cons => exact .arrayItem
      | nil => cases fill <;> constructor!
  case markExtension => exact .markExtension (markExtension_iff.mpr rfl)
  case commitReference => exact .commitReference (commitReference_iff.mpr rfl)
  case promote => exact .promote (promoteObject_iff.mpr rfl)
  case commitUnion => exact .commitUnion (unionCommit_iff.mpr rfl)
  case resumeScalar => exact .resumeScalar (Scalar.resume_iff.mpr rfl)
  case saveCall => exact .saveCall (saveCall_iff.mpr rfl)
  case throwValue => exact .throwValue (throwValue_iff.mpr rfl) (exceptionEntry_iff.mpr rfl)
  case endCatch => exact .endCatch (handlerExit_iff.mpr rfl)
  case endObject => exact .endObject (objectEnd_iff.mpr rfl)
  case baseCast => exact .convertBase (baseConversion_iff.mpr rfl)
  case initLocal => exact .initLocal (initialization_iff.mpr rfl)
  case evalField => exact .evalField (fieldPlan_iff.mpr rfl)
  case recordMember => exact .recordMember (memberPlan_iff.mpr rfl)
  case scalarMember => exact .scalarMember (memberPlan_iff.mpr rfl)
  case destroyMembers => simp only [dispatch, memberCode, List.append_assoc, List.cons_append, List.nil_append]; exact .destroyMembers
  case choose => exact .choose (select_iff.mpr rfl)
  case binary => exact .applyBinary (binary_iff.mpr rfl)
  all_goals constructor

theorem step_sound (h : step p s = some (label, t)) : Step p mode s t := by
  cases s with
  | final => contradiction
  | live code vs m =>
    cases code with
    | nil => cases h; exact .finish
    | cons cmd k =>
      have eq : (dispatch p cmd k vs m).snd = t := congrArg Prod.snd (Option.some.inj h : dispatch p cmd k vs m = (label, t))
      exact eq ▸ (dispatch_sound (p := p) (mode := mode) (cmd := cmd) (k := k) (vs := vs) (m := m))

theorem step_complete (h : Step p .fixed s t) : ∃ l, step p s = some (l, t) := by
  cases h
  case unionDecl h => cases unionDeclaration_iff.mp h; exact ⟨_, rfl⟩
  case unionAssign h => cases unionPlan_iff.mp h; exact ⟨_, rfl⟩
  case attachElement h => cases elementAttachment_iff.mp h; exact ⟨_, rfl⟩
  case startArray h => cases compositeStart_iff.mp h; exact ⟨_, rfl⟩
  case allocateArray h entry =>
    cases exceptionEntry_iff.mp entry
    cases arrayBound_iff.mp h
    exact ⟨_, rfl⟩
  case publishArray h => cases publishArray_iff.mp h; exact ⟨_, rfl⟩
  case aggregate h => cases aggregateInit_iff.mp h; exact ⟨_, rfl⟩
  case unionRead h => cases unionLoad_iff.mp h; exact ⟨_, rfl⟩
  case markExtension h => cases markExtension_iff.mp h; exact ⟨_, rfl⟩
  case commitReference h => cases commitReference_iff.mp h; exact ⟨_, rfl⟩
  case promote h => cases promoteObject_iff.mp h; exact ⟨_, rfl⟩
  case commitUnion h => cases unionCommit_iff.mp h; exact ⟨_, rfl⟩
  case arrayDecl h => cases arrayDeclaration_iff.mp h; exact ⟨_, rfl⟩
  case decl hd => cases declaration_iff.mp hd; exact ⟨_, rfl⟩
  case uninit h => cases defaultDeclaration_iff.mp h; exact ⟨_, rfl⟩
  case storeItem h => cases scalarStore_iff.mp h; exact ⟨_, rfl⟩
  case fillTail h => cases scalarTail_iff.mp h; exact ⟨_, rfl⟩
  case defaultArray h => cases scalarTail_iff.mp h; exact ⟨_, rfl⟩
  case place h => cases placement_iff.mp h; exact ⟨_, rfl⟩
  case placeDefault h => cases placement_iff.mp h; exact ⟨_, rfl⟩
  case placeClass h => cases classPlacement_iff.mp h; exact ⟨_, rfl⟩
  case endClass h => cases endClass_iff.mp h; exact ⟨_, rfl⟩
  case commitClass h => cases classUpdate_iff.mp h; exact ⟨_, rfl⟩
  case retireClass h => cases classRetirement_iff.mp h; exact ⟨_, rfl⟩
  case finishClass h => cases classUpdate_iff.mp h; exact ⟨_, rfl⟩
  case beginCtor h => cases launchCtor_iff.mp h; exact ⟨_, rfl⟩
  case valueConstruct h => cases launchCtor_iff.mp h; exact ⟨_, rfl⟩
  case destroy h => cases autoDestroy_iff.mp h; exact ⟨_, rfl⟩
  case abortPlacement h => cases placementAbort_iff.mp h; exact ⟨_, rfl⟩
  case endInt h => cases Memory.selectedTransition_iff.mp h; exact ⟨_, rfl⟩
  case resumeScalar h => cases Scalar.resume_iff.mp h; exact ⟨_, rfl⟩
  case saveCall h => cases saveCall_iff.mp h; exact ⟨_, rfl⟩
  case rethrow entry => cases exceptionEntry_iff.mp entry; exact ⟨_, rfl⟩
  case throwValue h entry =>
    cases exceptionEntry_iff.mp entry
    cases throwValue_iff.mp h
    exact ⟨_, rfl⟩
  case endCatch h => cases handlerExit_iff.mp h; exact ⟨_, rfl⟩
  case endObject hi => cases objectEnd_iff.mp hi; exact ⟨_, rfl⟩
  case convertBase hi => cases baseConversion_iff.mp hi; exact ⟨_, rfl⟩
  case initLocal hi => cases initialization_iff.mp hi; exact ⟨_, rfl⟩
  case binary hp => cases plan_iff.mp hp; exact ⟨_, rfl⟩
  case publish h => cases MP.eval_complete h; exact ⟨_, rfl⟩
  case invoke h => exact ⟨"invoke", by simp [step, dispatch, h]⟩
  case virtualCall h => exact ⟨"virtualCall", by simp [step, dispatch, h]⟩
  case unwindCleanup h => exact ⟨"unwindCleanup", by simp [step, dispatch, h]⟩
  case catchException h => exact ⟨"catchException", by simp [step, dispatch, h]⟩
  case terminate h => exact ⟨"terminate", by simp [step, dispatch, h]⟩
  case evalField hf => cases fieldPlan_iff.mp hf; exact ⟨_, rfl⟩
  case recordMember h => cases memberPlan_iff.mp h; exact ⟨_, rfl⟩
  case scalarMember h => cases memberPlan_iff.mp h; exact ⟨_, rfl⟩
  case destroyMembers => refine ⟨"destroyMembers", ?_⟩; simp [step, dispatch, memberCode]
  case choose hs => cases select_iff.mp hs; exact ⟨_, rfl⟩
  case applyBinary hb => cases binary_iff.mp hb; exact ⟨_, rfl⟩
  all_goals first | contradiction | exact ⟨_, rfl⟩

end Theseus
