import Endpoint
import Theseus.Library.Queue.ClientBranches
import Theseus.Logic.Subscript

/-! A constructed open test of the consumer, independent of the provider.
The backing array is zero-initialized, the output is a reference to its
third cell, and the fourth cell stays in the caller's frame. -/
noncomputable section
namespace Theseus.Tests.QueueEndpoint.Sample
open Library Library.Queue Library.Queue.Trace Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {p : Program} {V : Queue.View} {γ : GName} {k : Code} {vs : Stack}

def names : Queue.Client.Layout := ⟨"data","out","q",fun _ _ => "sample",true⟩
def site : Automatic.Site := ⟨names.data,({} : Memory).blocks,{},[{}]⟩
def initialized := site.install (Automatic.Site.active 4 ∅)
def contact : Expr := .binary ⟨.int,.lvalue,"sample"⟩ "[]" (names.dataArg 4 1)
  (Queue.Client.lit "sample" 2)
def reference : Stmt := .decl ⟨names.out,.int,true⟩ contact
def storageScope : Scope where
  names := [(names.out,advance site.addr 2),(names.data,site.addr)]
  owned := [site.addr.block]
def localScope : Fresh := ⟨initialized.blocks,names.queue,{},[storageScope,{}],site.addr⟩

theorem prepare : Exec p (.seq [names.array 4,reference]) site.before (parent localScope) := by
  have target : Slot initialized (advance site.addr 2) (Automatic.Site.active 4 ∅)
      0 .int .live (.num 0) :=
    ⟨Nat.one_ne_zero,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  have data : Eval p (names.dataArg 4 1) initialized (.ptr site.addr) initialized :=
    Eval.cast (Eval.var rfl) (by decide) rfl
  have idx : Eval p (Queue.Client.lit "sample" 2) initialized (.num (2 : Nat)) initialized :=
    Queue.Client.evalLiteral (by unfold Fits; decide)
  have e : Eval p contact initialized (.loc (advance site.addr 2)) initialized :=
    eval_subscript data idx target rfl
  refine Exec.seq (Automatic.Site.declareZeros (s := site) Nat.one_ne_zero
    (by decide) (by decide) (by decide)) ?_
  intro k vs
  refine To.step (u := .live (.eval contact :: .bind contact.info ⟨names.out,.int,true⟩ :: k)
    vs initialized) rfl rfl ?_
  exact (e _ _).trans (Segment.one rfl rfl)

theorem issue :
    world γ site.before ⊢ |==> (heap γ localScope.before ∗
      supply localScope γ 0 .auto 4 [0,0] 0 [0]) := by
  refine BIBase.Entails.trans of_scalar ?_
  have alloc : heap γ site.before ⊢ |==> (heap γ (site.install (Automatic.Site.active 4 ∅)) ∗
      owner γ localScope.base.block .auto .int 4 ∗ slice γ localScope.base 0 ([0,0] ++ [0,0])) :=
    Automatic.Site.zeroIssue (γ := γ) (s := site) (n := 4) Nat.one_ne_zero rfl
  have enter : heap γ (site.install (Automatic.Site.active 4 ∅)) ⊢ heap γ localScope.before :=
    heap.transport (fun _ _ h => h) rfl
  iintro W
  imod alloc $$ W with ⟨W,O,S⟩
  imodintro
  ihave W := enter $$ W
  iframe W
  unfold supply
  isplitl [S]
  · iexact S
  · iexact O

def inputs (p : Program) (V : Queue.View) : Calls p V localScope 2 where
  self := names.receiver "sample" false
  ref := names.variableAt 1 1
  arg := Queue.Client.lit "sample"
  info op := ⟨match op with | .size => .int | _ => .bool,.prvalue,"sample"⟩
  read := ⟨.int,.prvalue,"sample"⟩
  selfEval := by
    intro m live sc
    apply Queue.Client.evalReceiver live
    rw [Memory.lookup,sc]
    rfl
  refEval := by
    intro m _ sc
    apply Eval.var
    rw [Memory.lookup,sc]
    rfl
  argEval := by
    intro m x _ _ ok
    exact Queue.Client.evalLiteral ok

/-- Push to capacity, refuse the next push, then reuse the head slot after
a pop. The fourth pop fails and still loads the preceding value. -/
def steps : List Op := [.push 7,.push 8,.push 10,.pop 0,.push 9,.size,.pop 7,.pop 8,.pop 9]

theorem allowed : Legal 2 [] 0 steps := by
  simp [steps,Legal,Fifo.step,Trace.allowed,current,Fits]

theorem observations :
    answers 2 steps = [.pushed true,.pushed true,.pushed false,.popped true 7,
      .pushed true,.size 2,.popped true 8,.popped true 9,.popped false 9] := rfl

theorem rejected : ¬ Legal 2 [] 0
    [.push 7,.push 8,.push 10,.pop 0,.push 9,.size,.pop 7,.pop 8,.pop 8] := by
  simp [Legal,Fifo.step,Trace.allowed,current]

def runCode (p : Program) (V : Queue.View) (k : Code) := script (inputs p V)
  ⟨Queue.ty,.prvalue,"sample"⟩ (names.dataArg 4 1) (Queue.Client.lit "sample" 2) steps k

def readings (vs : Stack) : Stack :=
  [.num 9,.num 0,.num 9,.num 1,.num 8,.num 1,.num 2,.num 1,.num 7,.num 1,.num 0,.num 1,.num 1] ++ vs

def input (γ : GName) := supply localScope γ 0 .auto 4 [0,0] 0 [0]

def result (γ : GName) : Ensures :=
  fun e out word => iprop(∃ data : List Int,
    ⌜e = .fall ∧ word = [] ∧ data.length = 2 ∧
      Changes (parent localScope) out 21 (· = site.addr.block) ∧ Range out site.addr 4⌝ ∗
    supply localScope γ 0 .auto 4 data 9 [0])

/-- There are no free evaluation, legality, room or setup premises for the
script. The caller may choose any ordinary continuation and initial stack. -/
theorem checked (use : Contract p V) (ok : Object.Ordinary k) :
    Rule γ p (.live (runCode p V k) vs localScope.before) localScope.before
      (input γ) k (readings vs) (result γ) := by
  have ptr : Eval p (names.dataArg 4 1) localScope.destination (.ptr localScope.base)
      localScope.destination := Eval.cast (Eval.var rfl) (by decide) rfl
  have count : Eval p (Queue.Client.lit "sample" 2) localScope.destination
      (.num 2) localScope.destination := Queue.Client.evalLiteral (by unfold Fits; decide)
  have bound : Range (parent localScope) localScope.base 4 :=
    ⟨Nat.one_ne_zero,⟨Automatic.Site.active 4 ∅,rfl,rfl,rfl,by decide⟩,rfl⟩
  exact use localScope [0,0] [0] 0 (inputs p V) ⟨Queue.ty,.prvalue,"sample"⟩ _ _
    steps k vs γ 0 .auto 4 rfl rfl ptr count bound (by decide) (by decide)
    ok allowed (by decide)

end Theseus.Tests.QueueEndpoint.Sample
