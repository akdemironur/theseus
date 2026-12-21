import CountExpressions

namespace Theseus.Tests.CountControls
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection
open Library Logic Logic.Indexed

/-- The actual access path and both end states are tied to the selected
declaration, independently of the caller's source position. -/
theorem access (t : Search.Scalar) (r : Search.Mode)
    {w : Count.Range (dict t r)} {m : Memory} {i : Nat} {c : Block}
    (data : Ready w m i c) (bound : Bound w m) (more : i < w.last)
    (room : m.blocks.size + (dict t r).mode.extra 1 ≤ 2^31) :
    ∃ e, (Occurrence.Node.stmt (selected t r).fn.body).atPath [1,1,0,0,0,0] =
        some (.expr e) ∧
      let out := Method.padded m ((dict t r).mode.extra 1)
      OrdinaryEval Pair.a e m (.loc (w.owner.addr i)) out ∧
      out.blocks.size = m.blocks.size + (dict t r).mode.extra 1 := by
  let h := (dict t r).accessHole
  have mem : h ∈ (dict t r).schema.holes := by simp [h,Dict.schema]
  have found := (site t r h mem).resolves
  have ok := accepted t r
  exact ⟨h.term,found,ok.applyAt (selected t r) (exactSelection t r).1 h mem
    (ok.provider.current data bound more room) found⟩

def d := dict .signed .object

/-- Check the four selected keys against an independent description of
    the ABI. No application key participates in the generic expansion. -/
theorem abi (t : Search.Scalar) (r : Search.Mode) :
    let code := Search.Template.code ⟨t,0⟩
    let iter := match r with
      | .raw => "PK" ++ code
      | .object => "NS_8PositionI" ++ code ++ "EE"
    let provider := (dict t r).toProvider
    provider.cls = "bounded::Position<" ++ Search.Template.spelling ⟨t,0⟩ ++ ">" ∧
    provider.name = "_ZN7bounded9hit_countI" ++ iter ++ code ++ "EEiRT_RKS3_T0_" ∧
    provider.read = "_ZNK7bounded8PositionI" ++ code ++ "EdeEv" ∧
    provider.inc = "_ZN7bounded8PositionI" ++ code ++ "EppEv" ∧
    provider.neq = "_ZNK7bounded8PositionI" ++ code ++ "EneERKS1_" := by
  cases t <;> cases r <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Keep the original program and every dispatch key. A stale location
    on the counter initializer alone must invalidate the expansion. -/
theorem wrongPosition :
    ¬Accepted Pair.a {d with sites := {d.sites with initial := d.sites.result}} := by
  intro bad
  have eq := bad.selected (selected .signed .object) rfl
  have loc := congrArg (fun f => match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
    | some (.expr e) => e.info.atLoc | _ => "") eq
  exact (by decide : d.sites.initial ≠ d.sites.result) loc

#print axioms abi
#print axioms wrongPosition

/-- Replace the complete selected definition in place. Every input here
retains its name, signature, parameter IDs and declaration position. -/
def revised (body : Stmt) : Program :=
  {Pair.a with funcs := Pair.a.funcs.set 11 {d.fn with body}}

def replacement (body : Stmt) : Definition (revised body) :=
  ⟨d.name,{d.fn with body},rfl⟩

theorem signature (body : Stmt) :
    (replacement body).key = (selected .signed .object).key ∧
    (replacement body).signature = (selected .signed .object).signature ∧
    (revised body).funcs[11]? = some (replacement body).fn := ⟨rfl,rfl,rfl⟩

theorem reject (body : Stmt) (neq : body ≠ d.fn.body) : ¬ Accepted (revised body) d :=
  fun h => neq (congrArg Func.body (h.selected (replacement body) rfl))

def loopWith (guard test : Expr) (hit : Stmt) (result : Expr) := Stmt.block
  [d.init,.loop guard (.block [.branch test hit .skip,.eval d.step]) .skip true,
    .ret (some result)]

def wrongTest := Expr.binary (Dict.info d.sites.compare .bool) "!="
  (Dict.load d.sites.compare d.elem d.current) d.needle

theorem comparison : ¬Accepted (revised (loopWith d.more wrongTest d.hit d.result)) d := by
  apply reject
  intro eq
  have shape := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [1,1,0,0] with
    | some (.expr (.binary _ op ..)) => op | _ => "") eq
  exact (by decide : "!=" ≠ "==") shape

def converted := Expr.cast (Dict.info d.sites.result .int) "IntegralCast" (Dict.var d.sites.result .int d.hits)

theorem conversion : ¬Accepted (revised (loopWith d.more d.compare d.hit converted)) d := by
  apply reject
  intro eq
  have shape := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [2,0] with
    | some (.expr (.cast _ op _)) => op | _ => "") eq
  exact (by decide : "IntegralCast" ≠ "LValueToRValue") shape

theorem effect : ¬Accepted (revised (loopWith d.more d.compare .skip d.result)) d := by
  apply reject
  intro eq
  have shape := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [1,1,0,1] with
    | some (.stmt .skip) => true | _ => false) eq
  exact Bool.noConfusion (show true = false from shape)

def guard (name : String) (args : List Expr) := Expr.call (Dict.info d.sites.test .bool) name args
def args := [d.thisPtr d.sites.receiver d.sites.test,Dict.var d.sites.stop d.obj d.stop]

theorem wrongOverload : ¬Accepted (revised
    (loopWith (guard (dict .unsigned .object).neq args) d.compare d.hit d.result)) d := by
  apply reject
  intro eq
  have tag := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [1,0] with
    | some (.expr (.call _ name _)) => name | _ => "") eq
  exact (by decide : (dict .unsigned .object).neq ≠ d.neq) tag

theorem missingOperand : ¬Accepted (revised
    (loopWith (guard d.neq [d.thisPtr d.sites.receiver d.sites.test]) d.compare d.hit d.result)) d := by
  apply reject
  intro eq
  have arity := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [1,0] with
    | some (.expr (.call _ _ params)) => params.length | _ => 0) eq
  exact (by decide : 1 ≠ 2) arity

def captured := Expr.call (Dict.info d.sites.test .bool) d.neq
  [d.thisPtr d.sites.receiver d.sites.test,Dict.var d.sites.stop d.obj d.it]

theorem capture : ¬Accepted (revised (loopWith captured d.compare d.hit d.result)) d := by
  apply reject
  intro eq
  have tag := congrArg (fun s => match (Occurrence.Node.stmt s).atPath [1,0,1] with
    | some (.expr (.var _ id)) => id | _ => "") eq
  exact (accepted .signed .object).distinct.1 tag

def different : Record := {d.layout with fields := [⟨(dict .unsigned .object).field,d.ptr,false⟩]}
def stale := {Pair.a with records := Pair.a.records.set 1 different}

theorem wrongField : ¬Accepted stale d := by
  intro bad
  have actual : stale.records.find? (·.name == d.cls) = some different := rfl
  have required := bad.layout d.layout (by exact List.Mem.head _)
  have ids := congrArg (fun r => r.fields.map Param.id) (Option.some.inj (actual.symm.trans required))
  exact (by decide : [(dict .unsigned .object).field] ≠ [d.field]) ids

def operatorChange : Program :=
  {Pair.a with funcs :=
    Pair.a.funcs.set 3 {d.deref with body := .seq [.block [.ret none]]}}

theorem changedOperator : ¬Accepted operatorChange d := by
  intro bad
  have actual : operatorChange.funcs.find? (·.name == d.read) =
      some {d.deref with body := .seq [.block [.ret none]]} := rfl
  have required := bad.operator d.deref (by exact List.Mem.head _)
  have ret := congrArg (fun f => match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
    | some _ => true | none => false) (Option.some.inj (actual.symm.trans required))
  exact Bool.noConfusion (show false = true from ret)

def left := Dict.load d.sites.compare d.elem d.current
def right := d.needle
def compare := Dict.info d.sites.compare .bool

/-- The key-first branch is a genuine step of the object comparison,
including under the continuation reached after a true guard. -/
theorem orders (m : Memory) (k : Code) (vs : Stack) :
    CoreLife.outgoing Pair.a (.live (.eval d.compare :: k) vs m) =
    [.live (.eval left :: .eval right :: .binary compare "==" false :: k) vs m,
     .live (.eval right :: .eval left :: .binary compare "==" true :: k) vs m] := rfl

theorem missingOrder (m : Memory) (k : Code) (vs : Stack) :
    CoreLife.outgoing Pair.a (.live (.eval d.compare :: k) vs m) ≠
      [.live (.eval left :: .eval right :: .binary compare "==" false :: k) vs m] := by
  rw [orders]
  intro eq
  have len := congrArg List.length eq
  exact (by decide : 2 ≠ 1) len

theorem wrongCharge {m out : Memory} {writes : Nat → Prop}
    (ok : Changes m out (d.slots 4) writes) : ¬Changes m out 14 writes := by
  intro bad
  have eq := Nat.add_left_cancel (ok.size.symm.trans bad.size)
  exact (by decide : d.slots 4 ≠ 14) eq

theorem overflow :
    ¬Fits (2147483647+1) ∧
      arithmetic .int (2147483647+1) = .error (.ub "signed integer overflow") := by
  exact ⟨by unfold Fits; decide,rfl⟩

end Theseus.Tests.CountControls
