import GuardPopInput
import Theseus.Framework.SpatialPlan
import Theseus.Framework.Automatic.Mode
import Theseus.Applications.ChainCallerRead

/-! Pop removes a node and updates a separate output. Two loans return
    the updated output cell to its owner and then to the caller inventory.
    Neither loan contains the node that is being consumed. -/
noncomputable section
namespace GuardPop
open Theseus Library Library.IntList Applications.Lists Framework Framework.Automatic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {s : Site} {xs : List Node} {j n : Nat} {old x : Int}
  {i l t : Info} {id arg pos : String} {γ : GName} {us ws rs : List Binding}
  {before after saved : List Binding} {F : Assertion}

def inventoryAt (γ : GName) (j : Nat) (F : Assertion) (x : Int) :=
  iprop(output γ j x ∗ F)

theorem lendOutput :
    inventoryAt γ j F old ⊢ output γ j old ∗
      ∀ y, output γ j y -∗ inventoryAt γ j F y := by
  unfold inventoryAt
  iintro ⟨O,S⟩
  iframe O
  iintro %y Y
  iframe

theorem lendCell :
    output γ j old ⊢ integer γ ⟨j,0⟩ 0 old ∗
      ∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y := by
  unfold output
  iintro ⟨O,X⟩
  iframe X
  iintro %y Y
  iframe

set_option theseus.traceSpatial true in
theorem extract :
    Take iprop(V.own γ s xs ∗ inventoryAt γ j F old)
      iprop(V.own γ s xs ∗ integer γ ⟨j,0⟩ 0 old)
      iprop((∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
            (∀ y, output γ j y -∗ inventoryAt γ j F y)) := by
  fail_if_success cpp_reserve [@lendCell]
  cpp_reserve [@lendOutput, @lendCell]

set_option theseus.traceSpatial true in
theorem restore :
    (V.own γ s xs.tail ∗ integer γ ⟨j,0⟩ 0 x) ∗
      (∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
      (∀ y, output γ j y -∗ inventoryAt γ j F y) ⊢
        V.own γ s xs.tail ∗ inventoryAt γ j F x := by
  cpp_reserve

structure Route (V : View) : Prop where
  acquire : ∀ {γ s xs j F old},
    Take iprop(V.own γ s xs ∗ inventoryAt γ j F old)
      iprop(V.own γ s xs ∗ integer γ ⟨j,0⟩ 0 old)
      iprop((∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
            (∀ y, output γ j y -∗ inventoryAt γ j F y))
  close : ∀ {γ s} {xs : List Node} {j F x},
    (V.own γ s xs.tail ∗ integer γ ⟨j,0⟩ 0 x) ∗
      (∀ y, integer γ ⟨j,0⟩ 0 y -∗ output γ j y) ∗
      (∀ y, output γ j y -∗ inventoryAt γ j F y) ⊢
        V.own γ s xs.tail ∗ inventoryAt γ j F x

theorem consume (invoke : Invoke p V) (route : Route V)
    (first : Focus id (.chain s xs) (.chain s xs.tail) us before after ws)
    (second : Focus arg (.output arg j old) (.output arg j ((values xs).headD old)) before rs rs after)
    (dest : Focus arg (.output arg j old) (.output arg j old) us saved saved us)
    (names : (table V).scope us = (table V).scope ws)
    (disjoint : (table V).separate ws) (order : (table V).ordered ws)
    (space : n + (popped j old).cost xs ≤ 2^31) :
    Automatic.Expression (table V).book p us n
      (.call i popName [recv id pos l,.var t arg]) (boolean (!xs.isEmpty)) ws
      ((popped j old).cost xs) := by
  intro m rest γ k vs ok ordinary
  let newOutput := Binding.output arg j ((values xs).headD old)
  let inputs := [Binding.chain s xs, .output arg j old]
  let outputs := [Binding.chain s xs.tail, newOutput]
  have start : us.Perm (inputs ++ rs) := first.before.trans (.cons _ second.before)
  have finish : ws.Perm (outputs ++ rs) := first.after.trans (.cons _ second.after)
  have live : V.live m s xs := Table.extract (first.before) ok
  have current : Cell m j := Table.extract dest.before ok
  have inspect : heap γ m ∗ (table V).packed γ us ⊢ ⌜(table V).separate us⌝ := by
    iintro ⟨-,H⟩
    ihave ⟨%facts,-⟩ := Table.unpack $$ H
    ipureintro
    exact facts.1
  apply Rule.inspect inspect
  intro sep
  have away := Table.arrange sep start
  have pairwise := start.pairwise_iff (fun {_ _} => (table V).symm.symm _ _) |>.mp sep
  have pair := (List.pairwise_cons.mp (List.pairwise_append.mp pairwise).1).1 _ (.head _)
  have outside : ¬footprint s xs j := fun w => pair j (Binding.owns.mpr w) (.head _)
  have rule := invoke (popped j old) γ m s xs k vs ordinary live outside (by rwa [ok.size])
  have call := rule.unary (i := i) (self := recv id pos l) (arg := .var t arg)
    (receiver ok live first) (Eval.var (Table.accessed ok dest))
  have select : (table V).packed γ us ⊢
      V.own γ s xs ∗ inventoryAt γ j ((table V).bundle γ rs) old := by
    iintro H
    ihave ⟨-,B⟩ := Table.unpack $$ H
    have source := Table.perm (T := table V) (γ := γ) start
    exact source
  refine Take.rule call (Take.before select route.acquire) ?_
  intro exit out ev
  dsimp only [result,IntList.post,popped,IntList.Action.next,IntList.Action.output]
  iintro ⟨⟨%facts,R⟩,K⟩
  obtain ⟨rfl,rfl,active,change⟩ := facts
  have cell := maintained current outside change
  isplitl []
  · ipureintro
    have scope : m.scopes = (table V).scope us :: rest := ok.scopes
    rw [names] at scope
    refine ⟨rfl,rfl,ok.update start finish away (change.scopes.trans scope) cell.runtime
      (patch (us := [.output arg j old]) (ws := [newOutput]) ok.size change active ?_ ?_ ?_)⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      exact cell
    · intro z extra
      exact ⟨_,.head _,List.mem_singleton.mpr extra⟩
    · rintro z ⟨a,mem,owned⟩
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨_,.head _,owned⟩
  have closed := route.close (γ := γ) (s := s) (xs := xs) (j := j)
    (F := (table V).bundle γ rs) (x := (values xs).headD old)
  have replace := (Table.perm (T := table V) (γ := γ) finish.symm).trans
    (Table.pack disjoint order)
  dsimp only [Table.book]
  iapply (closed.trans replace) $$ [$R $K]

section
@[local cpp_ledger] def provider (spec : Spec p V) : Provider p Binding :=
  ⟨(table V).book, (table V).charge, Table.Destructor.cleanup (discharge spec.destroy)⟩

attribute [local cpp_operation] Applications.Lists.declare Applications.Lists.scalar
  Applications.Lists.push Applications.Lists.empty consume Applications.Lists.early Applications.Lists.read

theorem routed (route : Route V) (owners : Spec program V) : Complete program 39 := by
  cpp_client
  all_goals exact route
end

theorem client (owners : Spec program V) : Complete program 39 :=
  routed ⟨extract,restore⟩ owners

#print axioms lendOutput
#print axioms lendCell
#print axioms extract
#print axioms restore
#print axioms consume
#print axioms routed
#print axioms client
end GuardPop
