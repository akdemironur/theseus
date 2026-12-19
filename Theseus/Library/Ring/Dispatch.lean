import Theseus.Library.Ring.IteratorContract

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

variable {p : Program} {V : View} {m : Memory} {s : Site} {n g : Nat} {d : Addr} {xs : List Int} {x : Int}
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

theorem loadLoan {γ : GName} {s : Site} {d : Addr} {out : Memory}
    {post : Post} {hist : Logic.Word} {k : Code} {vs : Stack} {R : Assertion}
    (next : heap γ out ∗ V.own s n γ xs ∗ R ⊢ wp p (.live k (.num x :: vs) out) hist post)
    (atCall : String) :
    heap γ out ∗ V.loan s n γ xs d x ∗ R ⊢
      wp p (.live (.cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k) (.loc d :: vs) out)
        hist post := by
  unfold View.loan
  iintro ⟨H,⟨T,K⟩,R⟩
  ihave %fact := Indexed.agreement $$ [$H $T]
  obtain ⟨b,cell⟩ := fact
  have step : To p (.live (.cast ⟨.int,.prvalue,atCall⟩ "LValueToRValue" :: k)
      (.loc d :: vs) out) (.live k (.num x :: vs) out) := by
    refine Segment.one ?_ rfl
    let i : Info := ⟨.int,.prvalue,atCall⟩
    change [applyCast i "LValueToRValue" k (.loc d :: vs) out] = _
    have ok := cell.load (by intro bad; cases bad)
    simp [applyCast,Theseus.pop,i,castValue,ok,Bind.bind,Except.bind,checked]
    rfl
  ihave B := K $$ T
  iapply step.wp next $$ [$H $B $R]

end Theseus.Library.Ring.Client
