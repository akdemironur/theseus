import Theseus.Logic.CounterAllocation
import Theseus.Logic.GuardRules
import Theseus.Logic.ReturnRules

/-! Read the declarations and expression sites from the translation.
The storage changes below are independent of both constructor arguments
and of the integer returned by the reference call. No method runs here. -/
namespace Theseus.Logic.Counter.Main
open Object Guard
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

def statements : List Stmt :=
  match counter.funcs[4]!.body with
  | .block ss => ss
  | _ => []

def start (j : Nat) : Code :=
  (statements.drop j).map Instr.exec ++ [.leave,.endCall "main" .int]

def declId (j : Nat) :=
  match statements[j]! with
  | .seq [.decl p _] => p.id
  | _ => ""

def ctorInfo (s : Stmt) :=
  match s with
  | .seq [.decl _ (.construct i _ [_])] => i
  | _ => default

def ctorExpr (s : Stmt) :=
  match s with
  | .seq [.decl _ (.construct _ _ [e])] => e
  | _ => default

def ctorArg (j : Nat) :=
  match ctorExpr statements[j]! with
  | .lit _ n => n
  | _ => default

def callInfo :=
  match statements[2]! with
  | .seq [.decl _ (.call i _ [_])] => i
  | _ => default

def sumExpr :=
  match statements[3]! with
  | .ret (some e) => e
  | _ => default

def operands : Expr × Expr :=
  match sumExpr with
  | .binary _ _ l r => (l,r)
  | _ => default

def readArg :=
  match operands.2 with
  | .call _ _ [e] => e
  | _ => default

def first : Fresh := ⟨#[none],declId 0,{},[{}],by decide,by decide,rfl⟩

variable (n m z : Int)

def second : Fresh :=
  ⟨(first.after n).blocks,declId 1,first.scheduled,[{}],
    by simp [Fresh.after,Fresh.allocated],by simp [Fresh.after,Fresh.allocated,first],rfl⟩

def other := (second n).site

def y := addr ((second n).after m).blocks.size

def temp : Block :=
  { storage := .auto, phase := .reserved, ty := some .int, localDecl := some (declId 2)
    size := 1, fill := .uninit, cells := ∅ }

def result : Block :=
  {temp with phase := .live, cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num z)}

def scopes : List Scope :=
  let s := (second n).scheduled
  [{s with names := (declId 2,y n m) :: s.names, owned := (y n m).block :: s.owned},{}]

/-- Re-use the same location and generation in a larger caller store.
Check that the old receiver is still present in that store. -/
def extend (a : Site) (bs : StorageMap)
    (same : bs[a.root]? = a.bs[a.root]?) (room : a.bs.size ≤ bs.size) : Site :=
  {a with bs := bs
          accessible := by rw [same]; exact a.accessible
          bound := Nat.lt_of_lt_of_le a.bound room}

def c : Site :=
  extend first.site (((second n).after m).blocks.push (some temp)) rfl
    (by simp [Fresh.site,Fresh.after,Fresh.allocated,second])

def before : Memory := (c n m).mem n 0 (scopes n m)
def advanced : Memory := (c n m).mem z 3 (scopes n m)

/-- In the store returned by the reference call, start the lifetime of
the new integer local and focus the view on the second receiver. -/
def readSite : Site :=
  extend (other n) (holes (((second z).after m).blocks.push (some (result z))) 3)
    (by guard_eq)
    (by simp [other,holes_size,Fresh.site,Fresh.after,Fresh.allocated,second])

def ready : Memory := (readSite n m z).mem m 0 (scopes n m)
def doneReading : Memory := (readSite n m z).mem m 1 (scopes n m)
def postCall : Code := .initLocal callInfo ⟨declId 2,.int,false⟩ (y n m) :: start 3
def postRead : Code := .jump .ret :: start 4

theorem first_line : statements[0]! =
    first.stmt (ctorInfo statements[0]!) (ctorExpr statements[0]!) := rfl
theorem second_line : statements[1]! =
    (second n).stmt (ctorInfo statements[1]!) (ctorExpr statements[1]!) := rfl

theorem entry : To counter (initial counter) (.live (start 0) [] first.before) :=
  Arguments.block

theorem reserve : To counter (.live (start 2) [] ((second n).after m))
    (.live (.invoke callInfo advance [0] :: postCall n m) [.loc (c n m).view.loc] (before n m)) := by
  guard_block

theorem init_y : To counter (.live (postCall n m) [.num z] (advanced n m z))
    (.live (.eval sumExpr :: postRead) [] (ready n m z)) := by
  guard_block

theorem y_ready : HasInt (ready n m z) (y n m) (result z) z :=
  ⟨Nat.succ_ne_zero _,rfl,by guard_eq,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem y_done : HasInt (doneReading n m z) (y n m) (result z) z :=
  ⟨Nat.succ_ne_zero _,rfl,by guard_eq,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem get_arg : Eval counter readArg (ready n m z) (.ptr (readSite n m z).view.loc) (ready n m z) :=
  addressOf (Eval.cast (Eval.var rfl) (by decide) rfl) ((readSite n m z).view.address m 0 (scopes n m))

theorem read_room : (readSite n m z).view.slots + 0 < 2^31 := by
  simp [readSite,Site.view,extend,holes_size,Fresh.after,Fresh.allocated,second,first]

theorem pre_y : (advanced n m z).blocks[(y n m).block]? = some (some temp) := by guard_eq

theorem post_y : (ready n m z).blocks =
    (advanced n m z).blocks.setIfInBounds (y n m).block (some (result z)) := by guard_eq

theorem y_not_live {b : Block} {v : Int} (h : HasInt (advanced n m z) (y n m) b v) : False := by
  have eq : b = temp := Option.some.inj (Option.some.inj (h.present.symm.trans (pre_y n m z)))
  have live := h.live
  rw [eq] at live
  cases live

def dropY : Memory :=
  {doneReading n m z with blocks := (doneReading n m z).blocks.setIfInBounds (y n m).block none}

def dropMember (a : Site) (mem : Memory) : Memory :=
  {mem with blocks := (mem.blocks.setIfInBounds a.root none).setIfInBounds a.value none}

def dropOther := dropMember (readSite n m z) (dropY n m z)
def dropC := dropMember (c n m) (dropOther n m z)

def clean (objs : List Addr) : Code :=
  objs.map (fun a => .destroy "" (.loc a)) ++ [.expire,.jump .ret,.endCall "main" .int]

theorem pop_y (r : Int) : To counter (.live postRead [.num r] (doneReading n m z))
    (.live (clean [(other n).view.loc,(c n m).view.loc]) [.num r] (dropY n m z)) := by guard_block

theorem pop_other (r : Int) : To counter
    (.live (clean [(other n).view.loc,(c n m).view.loc]) [.num r] (dropY n m z))
    (.live (clean [(c n m).view.loc]) [.num r] (dropOther n m z)) := by guard_block

theorem pop_c (r : Int) : To counter (.live (clean [(c n m).view.loc]) [.num r] (dropOther n m z))
    (.live (clean []) [.num r] (dropC n m z)) := by guard_block

theorem finish (r : Int) : To counter (.live (clean []) [.num r] (dropC n m z)) (.final (.normal r)) := by
  guard_block

end Theseus.Logic.Counter.Main
