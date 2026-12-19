import Theseus.Library.Ring.IteratorSyntax
import Theseus.Library.Ring.IteratorLeave
import Theseus.Logic.MethodArgument

/-! Comparing a named iterator with a fresh end temporary. Both
iterators refer to the same live view. The method receiver is
evaluated before the explicit argument. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {I : IteratorView} {L : IteratorLifetime I}
  {m out : Memory} {it : IteratorResult} {s : Site} {n j : Nat} {xs : List Int}
  {γ : GName} {k : Code} {vs : Stack} {id parent : String} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem IteratorLifetime.extend (held : L.held it m)
    (keep : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : L.held it out :=
  L.preserve held fun j b _ hb =>
    ⟨b.cells,(keep j (Array.getElem?_eq_some_iff.mp hb).choose).trans hb⟩

namespace Client

theorem iterReceiver (alive : I.live it.site m) (name : m.lookup id = .ok (.loc it.site.loc))
    (op atVar : String) (readonly : Bool) :
    Eval p (iterAddress op atVar id readonly) m (.ptr it.site.loc) m := by
  apply Object.addressOf _ (I.address alive)
  cases readonly
  · exact Eval.var name
  · exact Eval.cast (Eval.var name) (by decide) rfl

def pastTemp (m : Memory) : IteratorResult := ⟨m.blocks,m.scopes,.past true⟩

theorem closeTemp {initial mid : Memory} {tmp : IteratorResult} {cost : Nat}
    {a : Addr} {t : Nat} (api : Iterators p V I L)
    (made : tmp.Constructed initial) (held : L.held tmp mid)
    (change : Changes initial mid cost tmp.owns)
    (rt : tmp.before.constantFloor = none)
    (next : heap γ (Method.padded tmp.before (tmp.dest.cost + cost)) ∗ R ⊢
      wp p (.live k vs (Method.padded tmp.before (tmp.dest.cost + cost))) hist Φ) :
    heap γ mid ∗ (I.own tmp.site γ a t ∗ tmp.storage γ) ∗ R ⊢
      wp p (.live (.leave :: k) vs mid) hist Φ := by
  have listing := change.scopes.trans made.scopes
  have runtime : mid.constantFloor = none := by
    have plain : tmp.scheduled.constantStart = none := by
      unfold IteratorResult.scheduled IteratorResult.caller
      cases tmp.dest <;> rfl
    simp only [Memory.constantFloor,listing,List.findSome?_cons,plain]
    exact rt
  apply To.wp (IteratorResult.leave listing (L.active held))
  refine api.retire tmp γ mid a t (.expire :: k) vs held runtime hist Φ R ?_
  intro e out ev
  iintro ⟨H,%facts,R⟩
  obtain ⟨rfl,rfl,gone⟩ := facts
  have leave := IteratorResult.expire made change gone
  have expired : To p (.live (.expire :: k) vs out)
      (.live k vs (Method.padded tmp.before (tmp.dest.cost + cost))) := by
    rw [← leave]
    exact Segment.one rfl rfl
  have transfer : heap γ out ⊢ heap γ (Method.padded tmp.before (tmp.dest.cost + cost)) := by
    refine heap.transport ?_ rt
    intro i b hb
    change (Object.holes tmp.bs (tmp.dest.cost + cost))[i]? = _
    rw [← IteratorResult.restored made change gone]
    exact hb
  ihave H := transfer $$ H
  simp only [resume,List.append_nil]
  iapply expired.wp next $$ [$H $R]

theorem compareEnd (api : Iterators p V I L) (method : isMethod p unequalName = true)
    (live : V.live s n m) (held : L.held it m)
    (name : m.lookup id = .ok (.loc it.site.loc)) (ring : m.lookup parent = .ok (.loc s.loc))
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (left op right : String)
    (next : heap γ (Method.padded m 10) ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live k (boolean (j != xs.length) :: vs) (Method.padded m 10)) hist Φ) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.eval (iterTest left op right id parent) :: k) vs m) hist Φ := by
  let tmp := pastTemp m
  let i : Info := ⟨.bool,.prvalue,left⟩
  let tail := Instr.invoke i unequalName [0,1] :: .leave :: k
  let endCall := IteratorResult.temporary tmp.dest right (self right parent false)
  let address := iterAddress op left id true
  have inner : V.live s n m.enter := V.extend live (fun _ _ => rfl) (V.range live).runtime
  have inside : L.held it m.enter := L.extend held (fun _ _ => rfl)
  have selfEval := iterReceiver (p := p) (L.live inside (V.range inner).runtime) name op left true
  have start : To p (.live (.eval (iterTest left op right id parent) :: k) vs m)
      (.live (.eval endCall :: tail) (.ptr it.site.loc :: vs) m.enter) := by
    let call := Expr.call i unequalName [address,endCall]
    refine To.step (u := .live (.eval call :: .leave :: k) vs m.enter) rfl rfl ?_
    exact (Arguments.member method).trans (selfEval _ _)
  apply start.wp
  have cost : tmp.bs.size + tmp.dest.cost ≤ 2^31 := by change m.blocks.size + 8 ≤ _; omega
  refine api.temporary tmp s n xs γ _ right tail _ live (by intro _ eq; cases eq)
    (receiver inner ring right false) (fun _ _ => phase _ _) cost hist Φ _ ?_
  intro e mid ev
  have index : tmp.dest.index xs.length = xs.length := rfl
  dsimp only [IteratorResult.acquired]
  rw [index]
  iintro ⟨H,⟨%facts,B,T,D⟩,I,R⟩
  obtain ⟨rfl,rfl,made,live',held',temp⟩ := facts
  have current := L.live (L.extend held made.prior) (V.range live').runtime
  have space : mid.blocks.size + Comparison.unequal.cost ≤ 2^31 := by
    rw [made.size]
    exact room
  have compare := api.compare .unequal s n it.site tmp.site j xs.length γ mid (.leave :: k) vs
    live' current temp (fun _ _ => phase _ _) space i [0,1]
    (.loc tmp.site.loc :: .ptr it.site.loc :: vs) rfl
  simp only [resume,List.append_nil,tail]
  simp only [Comparison.name] at compare
  iapply compare hist Φ iprop(tmp.storage γ ∗ V.own s n γ xs ∗ R) ?_ $$ [$H $I $T $D $B $R]
  intro exit after word
  iintro ⟨H,⟨%facts,I,T⟩,D,B,R⟩
  obtain ⟨rfl,rfl,_,_,_,step⟩ := facts
  have done := closeTemp (γ := γ) (a := s.loc) (t := xs.length) (k := k)
    (vs := boolean (j != xs.length) :: vs) (R := iprop(V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R))
    api made (L.changed held' step) (step.widen (fun _ h => h.elim)) (V.range live).runtime next
  simp only [resume,List.append_nil,Comparison.answer]
  iapply done $$ [$H $T $D $B $I $R]

end Client
end Theseus.Library.Ring
