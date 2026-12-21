import Theseus.Framework.LifetimeGrowth
import Theseus.Applications.Growth.Settlement
import Theseus.Library.Mini.Links

/-! A live cut of the selected copy_and_grow operation. Table refusal
    never acquires a complete temporary. Failed element construction
    restores the old vector while retaining actual budget changes.
    Successful publication invalidates the old dynamic allocations. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Mini.Grow Framework.LifetimeComposition
open Framework.LifetimeGrowth Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Own (s : Site) (q : Mini.State) (b : Budget) (γ : GName) :=
  usingPlan concrete concretePlan γ s q b

def FailedOwn (s : Site) (q : Mini.State) (b : Budget) (j : Nat) (code : Int) (γ : GName) :=
  iprop(Own s q b γ ∗ Catch.rights γ j code)

def tempSite (m : Memory) : Site := ⟨Applications.Rebuild.Syntax.tmp.1.id,m.blocks.size+3⟩

inductive Reply (m : Memory) (s : Site) (q : Mini.State) (b : Budget) (n : Nat)
    (last : Option Item) : Exit → Memory → Word → (GName → Assertion) → Prop where
  | table {out : Memory} (zero : b.allocations = 0)
      (change : RolledBack m out q.plan 12 (m.blocks.size+11) 71)
      (after : Ready out s q) (charged : PlanAt out q.plan b) :
      Reply m s q b n last (.raised (Catch.object (m.blocks.size+11))) out []
        (FailedOwn s q b (m.blocks.size+11) 71)
  | rolled {out : Memory} {v : Mini.State} {paid final : Budget} {d : Nat} {code : Int}
      (funded : b.allocations ≠ 0) (short : v.size < count q last)
      (values : v.contents = q.contents.take v.size)
      (bill : Copy.Passed (b.spend .allocation) v.size paid)
      (stop : Copy.Refused paid d code final)
      (change : RolledBack m out q.plan (16+9*v.size+d) (m.blocks.size+13+7*v.size+d) code)
      (after : Ready out s q) (charged : PlanAt out q.plan (counted final v.items))
      (once : (events m v.items).Nodup)
      (dead : ∀ j, v.owns (tempSite m) j → out.blocks[j]? = some none) :
      Reply m s q b n last (.raised (Catch.object (m.blocks.size+13+7*v.size+d))) out
        (events m v.items) (FailedOwn s q (counted final v.items) (m.blocks.size+13+7*v.size+d) code)
  | success {out : Memory} {v : Mini.State} {paid : Budget}
      (funded : b.allocations ≠ 0) (bill : Copy.Passed (b.spend .allocation) v.size paid)
      (length : v.size = count q last) (values : v.contents = desired q last)
      (capacity : v.cap = n)
      (change : Completed m out s q v (17+7*v.size+2*q.size))
      (after : Ready out s v) (charged : PlanAt out q.plan (counted paid q.items))
      (once : (completedEvents m q.items).Nodup) :
      Reply m s q b n last (.value .unit) out (completedEvents m q.items)
        (Own s v (counted paid q.items))

variable {p : Program} {m out : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Nat}
  {last : Option Item} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {e : Exit} {w : Word} {rights : GName → Assertion}

def input (m : Memory) (i : Info) (order : List Nat) (stack : Stack) (k : Code) : Port :=
  ⟨.invoke i growName order :: k,stack,.fall,m⟩

def Checked (p : Program) (m : Memory) (s : Site) (q : Mini.State) (b : Budget)
    (n : Nat) (last : Option Item) (i : Info) (order : List Nat) (stack vs : Stack) (k : Code) :=
  ∃ e out w rights, Reply m s q b n last e out w rights ∧
    ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside m (q.touches s))
      (input m i order stack k) ⟨k,vs,e,out⟩ (Own s q b γ) (rights γ) w

open Applications.Rebuild

theorem execute (link : Header.Linked library p) (old : Ready m s q)
    (credits : PlanAt m q.plan b) (legal : b.Legal) (reserved : m.blocks[0]? = some none)
    (source : Input Tracked.Members m s q last) (pos : 0 < n) (bound : n ≤ limit)
    (cap : count q last ≤ n) (actual : gather order stack = ([.ptr s.loc,.num n,.ptr (arg last)],vs))
    (ordinary : Object.Ordinary k) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+9*q.size+24 ≤ 2^31) :
    Checked p m s q b n last i order stack vs k := by
  by_cases zero : b.allocations = 0
  · have path := no_table (i:=i) link old credits zero actual ordinary safe (by omega)
    obtain ⟨change,current,same⟩ := refused_rollback old credits n (arg last)
    refine ⟨_,_,_,_,.table zero change current same,fun γ => ⟨path,?_,refund change old credits same⟩⟩
    exact added (change.effect.widen (fun _ hit => Or.inr hit))
  rcases fill (i:=i) link old credits legal zero reserved source pos bound cap actual ordinary safe
      (by omega) with built | rolled
  · obtain ⟨mid,v,paid,ready,steps,len,values,front⟩ := built
    have size := ready.frontier.size
    rw [temp_size] at size
    have max := count_max q last
    obtain ⟨out,move,change,after,charge⟩ :=
      Applications.Rebuild.commit (vs:=vs) link old ready ordinary (by omega)
    have path := front.trans move
    rw [List.nil_append,temporary_site] at path
    exact ⟨_,_,_,_,.success zero steps len values ready.frontier.cap change after charge
      (completed_once m old.layout.legal.separate),fun _ =>
      ⟨path,added change.effect,publish_storage change old credits after charge⟩⟩
  · obtain ⟨v,out,paid,final,d,code,lt,values,steps,halt,path,change,after,charge,once,dead⟩ := rolled
    exact ⟨_,_,_,_,.rolled zero lt values steps halt change after charge once dead,fun _ =>
      ⟨path,added (change.effect.widen (fun _ hit => Or.inr hit)),refund change old credits charge⟩⟩


theorem Reply.post (reply : Reply m s q b n last e out w rights) (γ : GName) :
    rights γ ⊢ Grow.post concrete concretePlan γ m s q b n last 0 e out w := by
  cases reply with
  | table zero change after current =>
    rw [Grow.post,ite_eq_left zero]
    dsimp only [refusedTable,FailedOwn]
    iintro H
    iframe
    ipureintro
    exact ⟨rfl,rfl,change,after.layout,current.layout⟩
  | @rolled _ v paid final d code funded lt values steps stop change after charge once dead =>
    rw [Grow.post,ite_eq_right funded,ite_eq_right (insufficient steps stop lt)]
    unfold refusedCopy FailedOwn
    iintro H
    iexists (⟨v,paid,final,d,code⟩ : Refusal)
    dsimp only [Refusal.budget,Refusal.site]
    iframe
    ipureintro
    rw [Nat.zero_add]
    exact ⟨rfl,rfl,once,lt,values,steps,stop,change,dead,after.layout,charge.layout⟩
  | @success _ v paid funded steps len values capacity change after charge once =>
    have ok := enough steps
    rw [len] at ok
    rw [Grow.post,ite_eq_right funded,ite_eq_left ok]
    unfold completed
    iintro H
    iexists v,paid
    iframe
    ipureintro
    rw [Nat.zero_add]
    exact ⟨rfl,rfl,once,steps,len,values,capacity,change,after.layout,after.layout.plan⟩

/-- Project the indexed cuts to the complete original contract for any
    valid call, including an argument borrowed from the receiver. -/
theorem spec (link : Header.Linked library p) :
    Grow.Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b n last k vs live valid legal reserved source pos bound cap ordinary safe room
    i order stack actual
  refine Rule.inspect (usingPlan.read (m:=m) (s:=s) (q:=q) (b:=b) live valid) ?_
  rintro ⟨old,credits⟩
  obtain ⟨e,out,w,rights,status,cut⟩ :=
    execute (i:=i) link old credits legal reserved source pos bound cap actual ordinary safe room
  exact (cut γ).rule (post := Grow.post concrete concretePlan γ m s q b n last 0)
    (fun _ => status.post γ)

theorem growth : Grow.Spec program concrete concretePlan Tracked.Members := spec linked

#print axioms growth
end GrowthReplay
