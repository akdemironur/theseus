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
  else [.eval a, .eval b, .binary i op false]

def applyBinary (i : Info) (op : String) (rev : Bool) (k : Code)
    (vs : Stack) (m : Memory) : State :=
  match vs with
  | x :: y :: rest =>
    let (a, b) := operands rev x y
    match binaryOp m i.ty op a b with
    | .ok (m', v) => .live k (v :: rest) m'
    | .error f => checked i (.error f)
  | _ => invalid "missing operands"

def execStmt (s : Stmt) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match s with
  | .skip => ("skip", .live k vs m)
  | .seq ss => ("seq", .live (ss.map Instr.exec ++ k) vs m)
  | .block ss => ("block", .live (ss.map Instr.exec ++ .leave :: k) vs m.enter)
  | .decl p e =>
    let scope := if needsTempScope p e then m.enter else m
    ("decl", .live (declareCode p e ++ k) vs scope)
  | .fieldInit p e => ("fieldInit", .live (.eval e :: .initField e.info p :: k) vs m)
  | .eval e => ("discard", .live (.eval e :: .drop :: k) vs m)
  | .ret none => ("retVoid", .live (.jump .ret :: k) (.unit :: vs) m)
  | .ret (some e) => ("ret", .live (.eval e :: .jump .ret :: k) vs m)
  | .branch t a b =>
    ("branch", .live (.eval t :: .choose t.info [.exec a] [.exec b] :: k) vs m)
  | .loop t b inc first =>
    let code := if first then loopTest t b inc else loopBody t b inc
    ("loop", .live (code ++ k) vs m)
  | .brk => ("brk", .live (unwind .brk k) vs m)
  | .cont => ("cont", .live (unwind .cont k) vs m)

def evalExpr (e : Expr) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match e with
  | .lit i n => ("lit", .live k (literal i n :: vs) m)
  | .var i x => ("var", readVar i x k vs m)
  | .cast i c a => ("cast", .live (.eval a :: .cast i c :: k) vs m)
  | .unary i op post a => ("unary", .live (.eval a :: .unary i op post :: k) vs m)
  | .binary i op a b => ("binary", .live (binaryCode i op a b ++ k) vs m)
  | .cond i t a b =>
    ("cond", .live (.eval t :: .choose i [.eval a] [.eval b] :: k) vs m)
  | .call i f args => ("call", .live (callCode i f args.zipIdx ++ k) vs m)
  | .initList _ xs => ("initList", .live (xs.map Instr.eval ++ .pack xs.length :: k) vs m)
  | .newObj i n x => ("newObj", .live (newCode i n x ++ k) vs m)
  | .deleteObj i arr a => ("deleteObj", .live (.eval a :: .free i arr :: k) vs m)
  | .member i a f => ("member", .live (.eval a :: .field i f :: k) vs m)
  | .construct i f args => ("construct", .live (ctorCode i f args.zipIdx ++ k) vs m)
  | .cleanup _ a => ("cleanup", .live (.eval a :: .leave :: k) vs m.enter)

def dispatch (p : Program) (cmd : Instr) (k : Code) (vs : Stack) (m : Memory) : Transition :=
  match cmd with
  | .exec s => execStmt s k vs m
  | .eval e => evalExpr e k vs m
  | .push v => ("push", .live k (v :: vs) m)
  | .drop => ("drop", .live k vs.tail m)
  | .bind i x => ("bind", declare i x k vs m)
  | .bindOuter i x => ("bindOuter", declareOuter i x k vs m)
  | .choose i yes no => ("choose", selectCode i yes no k vs m)
  | .again t b inc => ("again", .live (.exec inc :: (loopTest t b inc ++ k)) vs m)
  | .jump j => ("jump", .live (unwind j k) vs m)
  | .endCall f t => ("fall", fallthrough f t k vs m)
  | .cast i c => ("convert", applyCast i c k vs m)
  | .unary i op post => ("applyUnary", applyUnary i op post k vs m)
  | .binary i op rev => ("applyBinary", applyBinary i op rev k vs m)
  | .invoke i name order => ("invoke", invoke p i name order k vs m)
  | .pack n => ("pack", .live k (.list (vs.take n).reverse :: vs.drop n) m)
  | .alloc i arr init => ("alloc", allocate i arr init k vs m)
  | .heapObject i => ("heapObject", heapObject i k vs m)
  | .free i arr => ("free", deallocate i arr k vs m)
  | .leave => ("leave", .live (cleanupCode m ++ k) vs m)
  | .expire => ("expire", .live k vs m.leave)
  | .field i f => ("field", readField i f k vs m)
  | .initField i x => ("initField", initializeField i x k vs m)
  | .construct i f order => ("beginCtor", constructObject p i f order k vs m)
  | .register d obj => ("register", .live k (obj :: vs) (m.onExit d obj))
  | .destroy d obj => ("destroy", destroyObject p d obj k vs m)
  | .endObject obj => ("endObject", .live k vs (m.endRecord obj))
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

private theorem dispatch_sound :
    Step p mode (.live (cmd :: k) vs m) (dispatch p cmd k vs m).2 := by
  cases cmd
  case exec s =>
    cases s
    case ret e => cases e <;> constructor!
    all_goals constructor
  case eval e =>
    cases e
    case binary => exact .binary (plan_iff.mpr rfl)
    all_goals constructor!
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
  case binary hp => cases plan_iff.mp hp; exact ⟨_, rfl⟩
  case choose hs => cases select_iff.mp hs; exact ⟨_, rfl⟩
  case applyBinary hb => cases binary_iff.mp hb; exact ⟨_, rfl⟩
  all_goals first | contradiction | exact ⟨_, rfl⟩

end Theseus
