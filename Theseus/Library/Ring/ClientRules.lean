import Theseus.Library.Ring.Contract

/-! An independent consumer of the abstract ring contracts.
Calls use the declaration identities and locations supplied by the importer.
No constructor state, library implementation or concrete predicate is needed. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def var (loc id : String) (ty : Ty) : Expr := .var ⟨ty,.lvalue,loc⟩ id

def self (loc id : String) (readonly : Bool) : Expr :=
  let ty := Ty.record ringName
  let obj := var loc id ty
  .unary ⟨.ptr ty,.prvalue,loc⟩ "&" false
    (if readonly then .cast ⟨ty,.lvalue,loc⟩ "NoOp" obj else obj)

def query (loc id : String) (op : Query) : Expr :=
  let ty := match op with
    | .used | .limit => Ty.ulong
    | .empty | .full => Ty.bool
  .call ⟨ty,.prvalue,loc⟩ op.name [self loc id true]

def push (loc arg id source : String) : Expr :=
  .call ⟨.void,.prvalue,loc⟩ Overload.lvalue.name
    [self loc id false,.cast ⟨.int,.lvalue,arg⟩ "NoOp" (var arg source .int)]

def pop (loc id : String) : Expr :=
  .call ⟨.int,.prvalue,loc⟩ popFrontName [self loc id false]

variable {p : Program} {V : View} {m : Memory} {s : Site} {n g : Nat} {d : Addr} {x : Int}
  {γ : GName} {k : Code} {vs : Stack} {id source : String}

theorem receiver (live : V.live s n m) (name : m.lookup id = .ok (.loc s.loc))
    (loc : String) (readonly : Bool) : Eval p (self loc id readonly) m (.ptr s.loc) m := by
  apply Object.addressOf _ (V.address live)
  cases readonly
  · exact Eval.var name
  · exact Eval.cast (Eval.var name) (by decide) rfl

theorem read (api : Operations p V) (live : V.live s n m)
    (name : m.lookup id = .ok (.loc s.loc)) (phase : Object.Ordinary k)
    (room : m.blocks.size+1 ≤ 2^31) (xs : List Int) (op : Query) (loc : String) :
    Rule γ p (.live (.eval (query loc id op) :: k) vs m) m (V.own s n γ xs)
      k vs (V.afterQuery s n γ xs op m) :=
  (api.query op s n xs γ m k vs live phase room).nullary (receiver live name loc true)

theorem append (api : Operations p V) (live : V.live s n m)
    (name : m.lookup id = .ok (.loc s.loc)) (arg : m.lookup source = .ok (.loc d))
    (outside : s.outside d) (phase : Object.Ordinary k)
    (xs : List Int) (room : m.blocks.size + pushCost n xs ≤ 2^31) (loc atArg : String) :
    Rule γ p (.live (.eval (push loc atArg id source) :: k) vs m) m
      iprop(V.own s n γ xs ∗ integer γ d g x) k vs (V.afterPush s n γ xs d g x m) :=
  (api.push .lvalue s n xs d g x γ m k vs live outside phase room).unary
    (receiver live name loc false) (Eval.cast (Eval.var arg) (by decide) rfl)

theorem remove (api : Operations p V) (live : V.live s n m)
    (name : m.lookup id = .ok (.loc s.loc)) (phase : Object.Ordinary k)
    (room : m.blocks.size+12 ≤ 2^31) (xs : List Int) (loc : String) :
    Rule γ p (.live (.eval (pop loc id) :: k) vs m) m (V.own s n γ (x :: xs))
      k vs (V.afterPop s n γ x xs m) :=
  (api.pop s n x xs γ m k vs live phase room).nullary (receiver live name loc false)

/-- Contract for a push from a separate lvalue followed by a pop.
The result of the pop is available to the caller in the continuation. -/
def Exchange (p : Program) (V : View) (n : Nat) (xs : List Int)
    (x y : Int) (ys : List Int) (cost : Nat) : Prop :=
  ∀ s m id source d g γ k vs, V.live s n m →
    m.lookup id = .ok (.loc s.loc) → m.lookup source = .ok (.loc d) →
    s.outside d → Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
    ∀ loc atArg outLoc : String,
    Rule γ p (.live (.exec (.eval (push loc atArg id source)) :: .eval (pop outLoc id) :: k)
        vs m) m iprop(V.own s n γ xs ∗ integer γ d g x) k vs
      (fun e out _ => iprop(⌜e = .value (.num y) ∧ V.live s n out ∧
        out.blocks.size = m.blocks.size + cost ∧ out.scopes = m.scopes⌝ ∗
        V.own s n γ ys ∗ integer γ d g x))

theorem exchange {xs ys : List Int} {y : Int} {cost : Nat} (api : Operations p V)
    (window : Model.window n xs x = y :: ys) (budget : pushCost n xs + 12 = cost) :
    Exchange p V n xs x y ys cost := by
  intro s m id source d g γ k vs live name arg outside phase room loc atArg outLoc
  let tail := Instr.eval (pop outLoc id) :: k
  intro hist post R next
  apply To.wp (Segment.one (t := .live (.eval (push loc atArg id source) :: .drop :: tail)
    vs m) rfl rfl)
  apply append api live name arg outside (k := .drop :: tail) (fun m v => phase m v) xs
    (by omega) loc atArg hist post R
  intro e mid ev
  dsimp only [View.afterPush]
  rw [window]
  iintro ⟨H,⟨%facts,A,I⟩,R⟩
  obtain ⟨rfl,rfl,live',change⟩ := facts
  have name' : mid.lookup id = .ok (.loc s.loc) := by
    simpa only [Memory.lookup,change.scopes] using name
  have space := change.size
  have drop : To p (.live (.drop :: tail) (.unit :: vs) mid) (.live tail vs mid) := Segment.one rfl rfl
  dsimp only [resume]
  have step := remove (γ := γ) (vs := vs) (x := y) api live' name' phase (by omega) ys outLoc
    (hist ++ pushEvents m n xs) post iprop(integer γ d g x ∗ R) (fun e out events => by
      dsimp only [View.afterPop]
      iintro ⟨H,⟨%result,A⟩,I,R⟩
      obtain ⟨rfl,rfl,live'',change'⟩ := result
      rw [List.append_assoc]
      iapply next (.value (.num y)) out (pushEvents m n xs ++ Pop.events mid)
      dsimp only
      iframe
      ipureintro
      exact ⟨rfl,live'',by rw [change'.size,space,Nat.add_assoc,budget],change'.scopes.trans change.scopes⟩)
  iapply drop.wp step $$ [$H $A $I $R]

end Theseus.Library.Ring.Client
