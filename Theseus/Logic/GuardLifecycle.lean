import Theseus.Logic.GuardRules
import Theseus.Logic.GuardLocal

namespace Theseus.Logic.Guard

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def body := restore.funcs[3]!.body
def statements : List Stmt :=
  match body with
  | .block ss => ss
  | _ => []

def entering (c : Caller) (n a b : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b)],
    params :: c.scopes⟩

/-- Construction binds the reference, initializes the copy and leaves
exactly one scheduled cleanup in the enclosing scope. -/
def Constructor : Prop :=
  ∀ c n a b (k : Code) (vs : Stack),
    To restore (.live (.exec statements[0]! :: k) vs (entering c n a b).enter)
      (.live k vs (constructed c n a b)) ∧
    Obligation (constructed c n a b) n

def objTy := Ty.record "Restore"
def ctor := "_ZN7RestoreC1ERi"
def slot : Param := ⟨"d2",.int,true⟩
def copy : Param := ⟨"d3",.int,false⟩
def localGuard : Param := ⟨"d7",objTy,false⟩

def thisCell : Block :=
  {storage := .auto, size := 1, ty := some (.ptr objTy), fill := .uninit,
    cells := Std.TreeMap.ofList [(0,Value.ptr obj)]}

def site (pos : String) (ty : Ty := .int) (cat : Cat := .lvalue) : Info :=
  ⟨ty,cat,"tests/fixtures/logic/restore.cpp:" ++ pos⟩

def fresh : Block :=
  {storage := .auto, size := 1, ty := some objTy, fill := .uninit, cells := ∅,
   phase := .reserved, localDecl := some "d7"}

def destination (c : Caller) (n a b : Int) : Memory :=
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b),some fresh],
   {guardScope with exits := []} :: params :: c.scopes⟩

/-- During construction the member already has storage, and there is
no destructor on the scope. -/
def building (c : Caller) (n a b : Int) (reference initialized : Bool) : Memory :=
  let owner := {guardBlock with phase := .constructing, fields :=
    [⟨"d2",true,if reference then some x else none,0⟩,⟨"d3",false,some saved,8⟩]}
  let member := if initialized then savedBlock n
    else {savedBlock n with phase := .reserved, cells := ∅}
  ⟨#[none,some (c.cell n),c.left,c.right,some (integer a),some (integer b),
     some owner,some member,some thisCell],
   {names := [("d1",x),("this",addr 8)],owned := [8]} ::
     {guardScope with exits := []} :: params :: c.scopes⟩

def bindRef := Expr.var (site "7:28") "d1"
def loadRef := Expr.cast (site "7:38" .int .prvalue) "LValueToRValue"
    (.var (site "7:38") "d1")

theorem init_slot (c : Caller) (n a b : Int) :
    Exec restore (.fieldInit slot bindRef) (building c n a b false false)
      (building c n a b true false) :=
  Exec.intField (v := .loc x) (target := .loc obj) (Eval.var rfl) (fun _ _ => rfl) rfl rfl

theorem init_saved (c : Caller) (n a b : Int) :
    Exec restore (.fieldInit copy loadRef) (building c n a b true false)
      (building c n a b true true) := by
  have h : HasInt (building c n a b true false) x (c.cell n) n :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact Exec.intField (target := .loc obj) ((Eval.var rfl).load h) (fun _ _ => rfl) rfl rfl

def ctorSite := site "12:13" objTy .prvalue
def ctorArg := Expr.var (site "12:19") "d4"

def ctorTail (k : Code) : Code :=
  .endCall ctor .void :: .drop :: .register dtor (.loc obj) :: .initLocal ctorSite localGuard obj :: k

theorem ctor_dispatch (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    To restore (.live (.exec statements[0]! :: k) vs (entering c n a b).enter)
      (.live (.exec restore.funcs[1]!.body :: ctorTail k) vs (building c n a b false false)) := by
  have arg : Eval restore ctorArg (destination c n a b) (.loc x) (destination c n a b) :=
    Eval.var rfl
  refine Segment.trans (v := []) (w := []) ?_ (To.constructOne (ctor := ctor) (i := ctorSite)
    (k := .initLocal ctorSite localGuard obj :: k) (vs := vs) arg ?_)
  · guard_block
  · guard_eq

theorem constructor_body : Constructor := by
  intro c n a b k vs
  refine ⟨(ctor_dispatch c n a b k vs).trans (w := []) ?_, ctor_owns ..⟩
  let rest : Code := .exec (.block []) :: ctorTail k
  have fst := init_slot c n a b (.exec (.fieldInit copy loadRef) :: rest) vs
  have snd := init_saved c n a b rest vs
  refine To.step rfl rfl (fst.trans (snd.trans ?_))
  dsimp only [rest]
  have reg := To.register (p := restore) (m := {constructed c n a b with
    blocks := (constructed c n a b).blocks.setIfInBounds obj.block
      (some {guardBlock with phase := .constructing})
    scopes := {guardScope with exits := []} :: params :: c.scopes})
    (k := .initLocal ctorSite localGuard obj :: k) (vs := vs) dtor (.loc obj)
  refine Segment.trans (v := []) (w := []) ?_ (reg.trans ?_)
  · guard_block
  · guard_block

/-- The body may run during propagation, with the exception still live,
or on a pending return. Restoration precedes release of the guard. -/
def Destructor : Prop :=
  ∀ c n a b v unwind (k : Code) (vs : Stack),
    Obligation (owed c n a b v unwind) n →
    Segment restore (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v unwind))
      (.live k vs (destroyed c n a b v unwind)) [event] ∧
    (destroyed c n a b v unwind).load (.loc x) = .ok (.num n)

def destroying (c : Caller) (n a b v : Int) (unwind : Bool) : Memory :=
  let m := owed c n a b v unwind
  let this := addr m.blocks.size
  ⟨(m.blocks.setIfInBounds obj.block (some {guardBlock with phase := .destroying})).push
      (some thisCell), {names := [("this",this)], owned := [this.block]} :: m.scopes⟩

def dtorTail (k : Code) : Code :=
  .endCall dtor .void :: .barrier :: .drop :: .destroyMembers (.loc obj) :: .barrier :: k

theorem dtor_dispatch (c : Caller) (n a b v : Int) (unwind : Bool) (k : Code) (vs : Stack)
    (token : Obligation (owed c n a b v unwind) n) :
    Segment restore (.live (.destroy dtor (.loc obj) :: k) vs (owed c n a b v unwind))
      (.live (.exec restore.funcs[2]!.body :: dtorTail k) vs (destroying c n a b v unwind)) [event] := by
  refine Segment.enterDestructor (after := {guardBlock with phase := .destroying})
    token.live rfl rfl ?_ ?_ rfl
  · cases unwind <;> guard_eq
  · cases unwind <;> rfl

def receiver (pos : String) : Expr :=
  .unary (site pos objTy) "*" false (.cast (site pos (.ptr objTy) .prvalue) "LValueToRValue"
    (.var (site pos (.ptr objTy)) "this"))

def source := Expr.cast (site "8:25" .int .prvalue) "LValueToRValue"
  (.member (site "8:25") (receiver "8:25") "d3")

def dest := Expr.member (site "8:18") (receiver "8:18") "d2"

def assignment := Stmt.eval (.binary (site "8:18") "=" dest source)

theorem receiver_eval (c : Caller) (n a b v : Int) (unwind : Bool) (pos : String) :
    let m := (destroying c n a b v unwind).enter
    Eval restore (receiver pos) m (.loc obj) m := by
  cases unwind <;>
    exact Eval.dereference (v := .ptr obj) (Eval.cast (Eval.var rfl) (by decide) rfl) rfl

/-- Read the saved field, select the external cell through the reference
field, and perform the checked assignment through that alias. -/
theorem restore_assignment (c : Caller) (n a b v : Int) (unwind : Bool) :
    let m := (destroying c n a b v unwind).enter
    Exec restore assignment m (putInt m x (c.cell v) n) := by
  intro m
  have h : HasInt m x (c.cell v) v := by
    cases unwind <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have h' : HasInt m saved (savedBlock n) n := by
    cases unwind <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have src : Eval restore source m (.num n) m := by
    refine Eval.load (Eval.member (receiver_eval c n a b v unwind "8:25") ?_) h'
    cases unwind <;> rfl
  have dst : Eval restore dest m (.loc x) m := by
    refine Eval.member (receiver_eval c n a b v unwind "8:18") ?_
    cases unwind <;> rfl
  exact Exec.discard (Eval.assign src dst h)

theorem destructor_body : Destructor := by
  intro c n a b v unwind k vs token
  have enter := dtor_dispatch c n a b v unwind k vs token
  have assign := restore_assignment c n a b v unwind (.leave :: dtorTail k) vs
  refine ⟨enter.trans (w := []) (Segment.trans (v := []) (w := []) ?_ (assign.trans ?_)),
    (restored ..).1⟩
  · guard_block
  · cases unwind <;> guard_block

end Theseus.Logic.Guard
