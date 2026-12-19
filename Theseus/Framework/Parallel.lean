import Theseus.Framework.Critical

/-! Composition for two arbitrary finite scripts of the same protected
integer operation. Invocation and reply do not charge an operation.
Unlock commits the private result and advances the shared state once. -/
noncomputable section
namespace Theseus.Framework.Scoped
open Logic Logic.Indexed Library.Concurrent Iris Iris.BI
local bi (IProp CppGF)

structure Layout (O : Type) where
  id : String
  name : String
  initLoc : String
  retLoc : String
  sync : List Stmt
  scripts : Bool → List O
  atOp : Bool → O → Invocation

variable {O : Type} {d : Layout O} {f : Int → Int} {x n : Int} {p : Program}
  {γ : GName} {m : Memory} {ws : Workers O Int} {h : Log O Int}

def Layout.ret (d : Layout O) : Expr :=
  .cast ⟨.int,.prvalue,d.retLoc⟩ "LValueToRValue" (.var ⟨.int,.lvalue,d.retLoc⟩ d.id)

def Layout.source (d : Layout O) (n : Int) : Library.Concurrent.Source O Int :=
  { worker d.id d.name d.atOp with
    pre := [Automatic.Site.localInt d.id d.initLoc n]
    sync := d.sync
    post := [.ret (some d.ret)]
    scripts := d.scripts
    initialOut := fun _ => 0 }

def iterate (f : Int → Int) : Nat → Int → Int
  | 0, z => z
  | k+1, z => iterate f k (f z)

def future (f : Int → Int) : Nat → Int → List Int
  | 0, _ => []
  | k+1, z => f z :: future f k (f z)

def committed : Event O Int → Option Int
  | .commit _ _ z => some z
  | _ => none

def Layout.count (d : Layout O) := (d.scripts false).length + (d.scripts true).length

/-- Trace invariant for all finite prefixes. Both workers may have
outstanding calls. The result projection preserves every release. -/
theorem linear (tr : Trace (d.source n) (model f n) ws h x) :
    iterate f (remaining ws) x = iterate f d.count n ∧
    h.filterMap committed ++ future f (remaining ws) x = future f d.count n := by
  induction tr with
  | empty => exact ⟨rfl,rfl⟩
  | call _ idle todo ih =>
    simpa only [remaining_call idle todo,List.filterMap_append,List.filterMap_cons,
      committed,List.filterMap_nil,List.append_nil] using ih
  | @commit ws h x t op a z y _ wait result ih =>
    have change : y = f x := (congrArg Prod.snd result).symm
    have seen : a = f x := (congrArg (fun v => v.1.1) result).symm
    rw [remaining_wait wait a z,iterate,future] at ih
    rw [change,List.filterMap_append]
    simpa [committed,seen] using ih
  | ret _ replied ih =>
    simpa [remaining_ret replied,List.filterMap_append,List.filterMap_cons,committed] using ih

theorem joined (tr : Trace (d.source n) (model f n) ws h x)
    (complete : ∀ t, (ws t).complete) :
    x = iterate f d.count n ∧ h.filterMap committed = future f d.count n := by
  have finished : remaining ws = 0 := by
    simp [remaining,Worker.due,(complete false).1,(complete false).2,
      (complete true).1,(complete true).2]
  simpa [finished,iterate,future] using linear tr

theorem init (ok : Fits n) :
    world γ {} ⊢ |==> (∃ u,
      ⌜To p (d.source n).setup (.live [] [] u) ∧
        (model (O:=O) f n).room (remaining (d.source n).workers) u⌝ ∗
      (resources d.id).both γ n (d.source n).workers u) := by
  have start : world γ {} ⊢ heap γ (site d.id).before :=
    of_scalar.trans (heap.transport (fun _ _ h => h) rfl)
  have alloc := Automatic.Site.intIssue (s:=site d.id) (γ:=γ) (z:=n) (Nat.succ_ne_zero _) rfl
  have run := Automatic.Site.declareInt (s:=site d.id) (p:=p) (loc:=d.initLoc)
    (Nat.succ_ne_zero _) (by change ({} : Memory).blocks.size < 2^31; decide) ok [] []
  change heap γ (site d.id).before ⊢ |==> (heap γ (store d.id n) ∗
    owner γ (site d.id).addr.block .auto .int 1 ∗ integer γ (site d.id).addr 0 n ∗ emp) at alloc
  simp only [Resources.both,resources,model]
  iintro W
  ihave W := start $$ W
  imod alloc $$ W with ⟨W,A,X,-⟩
  imodintro
  iexists store d.id n
  iframe
  ipureintro
  refine ⟨⟨run,?_⟩,ok,rfl⟩
  unfold Model.room
  simp only [Nat.zero_mul,Nat.add_zero]
  change ({} : Memory).blocks.size + 1 ≤ 2^31
  decide

def Empty (u : Memory) := ∀ (j : Nat) b, u.blocks[j]? ≠ some (some b)
def returning : Code := [.jump .ret,.endCall "main" .int]

/-- Main has recovered the shared and private resources from both
workers. Check retirement before the final state erases memory. -/
theorem cleanup :
    (resources d.id).both γ x ws m ⊢ |==> (⌜To p ((d.source n).finish m)
        (.live returning [.num x] m.leave) ∧ Empty m.leave ∧ m.leave.scopes = [{}]⌝ ∗
      heap γ m.leave) := by
  let u := store d.id x
  let s := site d.id
  have result : Eval p d.ret u (.num x) u := by
    apply Eval.load _ (live d.id x)
    apply Eval.var
    simp [u,store,site,Automatic.Site.install,Memory.lookup,List.lookup,Pure.pure,Except.pure]
  have finish : To p ((d.source n).finish u) (.live returning [.num x] u.leave) :=
    (Arguments.ret result).trans (Arguments.jumpScope rfl)
  have empty : Empty u.leave := by
    intro j b
    change (({} : Memory).blocks.push none)[j]? ≠ _
    rw [Array.getElem?_push]
    split
    · simp
    · cases j <;> simp
  have alloc : Allocation u s.addr.block (s.liveInt x) .auto .int [x].length :=
    ⟨Nat.succ_ne_zero _,s.present _,rfl,rfl,rfl⟩
  have same : ∀ k, k ≠ s.addr.block → u.leave.blocks[k]? = u.blocks[k]? := by
    intro k diff
    change (s.blocks.push none)[k]? = (s.blocks.push (some (s.liveInt x)))[k]?
    change k ≠ s.blocks.size at diff
    simp [Array.getElem?_push,diff]
  have retire := retire_array (γ:=γ) (g:=0) (xs:=[x]) alloc rfl same rfl
  change heap γ (store d.id x) ∗ owner γ (site d.id).addr.block .auto .int 1 ∗
    integer γ (site d.id).addr 0 x ∗ emp ⊢ |==> heap γ (store d.id x).leave at retire
  simp only [Resources.both,resources]
  iintro ⟨W,⟨%h,X⟩,-,-,A⟩
  obtain ⟨_,rfl⟩ := h
  imod retire $$ [$W $A $X] with W
  imodintro
  iframe
  ipureintro
  exact ⟨finish,empty,rfl⟩

theorem verify {Q : Log O Int → Int → Prop} (entry : initial p = (d.source n).main)
    (ok : Fits n) (impl : Implements p (d.source n).toInterface (model f n) (resources d.id))
    (post : ∀ h, h.filterMap committed = future f d.count n → Q h (iterate f d.count n)) :
    Verified p (d.source n) (model f n) (resources d.id) Q := by
  refine ⟨entry,fun _ _ _ => trivial,fun _ => init ok,impl,?_⟩
  intro γ ws h x m trace done _
  obtain ⟨eq,calls⟩ := joined trace done
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup (p:=p) (d:=d) (n:=n) $$ H with ⟨%facts,W⟩
  obtain ⟨steps,_,scopes⟩ := facts
  have none : m.leave.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  have exit := steps.trans (Arguments.mainReturn none)
  imodintro
  iapply exit.wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  exact eq.symm ▸ post h calls

end Theseus.Framework.Scoped
