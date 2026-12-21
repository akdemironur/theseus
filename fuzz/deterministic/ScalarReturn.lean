import Theseus.Framework.RangeReads
import Theseus.Framework.ScalarCall

/-! Open caller for an imported main that returns a read-only query on
    a prefix of its local array. The suffix and other locals stay framed.
    No provider, generated loop or particular parameter order is needed. -/
noncomputable section
namespace Theseus.Framework.Buffer.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

private theorem returned {p : Program} {m : Memory} {ds : Ledger}
    {answer : Int} {γ : GName} (s : ScopeOK m ds) :
    heap γ m ∗ Holdings γ ds ⊢
      wp p (.live [.jump .ret, .leave, .endCall "main" .int] [.num answer] m)
        [] (results (· = answer) (fun _ => False)) := by
  have plain : m.actions = [] := by simp [Memory.actions,s.names,lexical,Memory.interleaveExits]
  apply To.wp (Arguments.jumpScope plain)
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod cleanup s $$ H with ⟨W,%closed⟩
  imodintro
  have noOuter : m.leave.actions = [] := by
    simp [Memory.actions,closed.1,Memory.interleaveExits]
  iapply (Arguments.mainReturn noOuter).wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  rfl

theorem ClientPlan.returnQuery {α : Type} {p : Program} {id fn : String}
    {ds : Ledger} {xs : List Int} {n : Nat} {info : Info} {args : List Expr}
    {layout : Scalar.Layout α} {domain : List Int → α → Prop}
    {cost : Nat → Nat} {result : List Int → α → Int}
    (contract : Scalar.Contract p fn layout domain cost result)
    (length : Nat) (input : α) (bound : length ≤ xs.length)
    (valid : domain (xs.take length) input)
    (room : n + cost length ≤ 2^31)
    (reads : ∀ m, Ready m id ds xs n → Known m (table id ds xs) →
      List.Forall₂ (fun e v => Eval p e m v m) args
        ((layout ⟨home id,0⟩ length input).map Scalar.Arg.value)) :
    ClientPlan p id ds xs n [.ret (some (.call info fn args))]
      (result (xs.take length) input) := by
  intro γ m ready
  let a : Addr := ⟨home id,0⟩
  let left := xs.take length
  let right := xs.drop length
  have len : left.length = length := by simp [left,bound]
  have whole : left ++ right = xs := List.take_append_drop _ _
  have split := slice.split (γ := γ) (a := a) (g := 0) left right
  have join := slice.join (γ := γ) (a := a) (g := 0) left right
  rw [whole] at split join
  have runtime : m.constantFloor = none := by simp [Memory.constantFloor,ready.scope.names,lexical]
  have within : a.block < m.blocks.size := (Array.getElem?_eq_some_iff.mp ready.block.choose_spec.1).choose
  have live : left ≠ [] → Range m a left.length := fun _ =>
    ready.range (by rw [len, Nat.zero_add]; exact bound)
  have get : heap γ m ∗ Owned γ id ds xs ⊢ ⌜Known m (table id ds xs)⌝ :=
    BIBase.Entails.trans (sep_mono_right Ownership) known
  let frame := iprop(slice γ (advance a left.length) 0 right ∗ charge γ id ds xs.length)
  let tail : Code := [.jump .ret, .leave, .endCall "main" .int]
  apply To.wp (t := .live (.eval (.call info fn args) :: tail) [] m)
  · exact Segment.one rfl rfl
  iintro H
  ihave %owns := get $$ H
  have call := contract.call (γ := γ) (g := 0) (xs := left) (i := info) (exprs := args)
    input valid (by rw [len,ready.count]; exact room) runtime within live
    (by rw [len]; exact reads _ ready owns) tail []
  iapply Rule.use (call.frame frame)
  · intro e out ev
    unfold frame
    iintro ⟨W,⟨%ok,X⟩,Y,F⟩
    obtain ⟨rfl,_,rfl,post,_⟩ := ok
    have finish := ready.after (ys := xs) post rfl
    ihave restored := join $$ [$X $Y]
    have assemble := Ownership (γ := γ) (id := id) (ds := ds) (xs := xs)
    unfold Owned at assemble
    ihave held := assemble $$ [$restored $F]
    simp only [Logic.resume,List.append_nil]
    iapply returned finish.scope
    iframe
  · unfold frame Owned
    ihave ⟨W,X,F⟩ := H
    ihave ⟨L,R⟩ := split $$ X
    iframe

end Theseus.Framework.Buffer.Caller
end
