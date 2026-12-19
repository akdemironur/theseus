import Theseus.Library.Ring.IteratorGuard
import Theseus.Library.Ring.ClientEval

/-! An ordinary traversal step through the public iterator API. The
caller reads the selected element, restores the borrowed ticket and
can then advance. The end position is excluded from both operations. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {I : IteratorView} {m : Memory}
  {it : IteratorResult} {s : Site} {n j : Nat} {xs : List Int} {x : Int}
  {γ : GName} {k : Code} {vs : Stack} {id : String} {hist : Logic.Word}
  {Φ : Post} {R : Assertion}

theorem readAt (api : IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
    (name : m.lookup id = .ok (.loc it.site.loc)) (valid : xs[j]? = some x)
    (phase : Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2^31)
    (op atVar : String)
    (next : ∀ out, Changes m out 10 (fun _ => False) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
        wp p (.live k (.num x :: vs) out) (hist ++ derefEvents m) Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.eval (iterRead op atVar id) :: k) vs m) hist Φ := by
  let tail := Instr.cast ⟨.int,.prvalue,op⟩ "LValueToRValue" :: k
  let call := Expr.call ⟨.int,.lvalue,op⟩ derefName [iterAddress op atVar id true]
  apply To.wp (Segment.one (t := .live (.eval call :: tail) vs m) rfl rfl)
  have run := api.deref s n xs it.site j x γ m tail vs live active valid
    (fun _ _ => phase _ _) room
  iintro ⟨H,B,T,R⟩
  iapply run.nullary (i := ⟨.int,.lvalue,op⟩) (iterReceiver active name op atVar true)
    hist Φ R ?_ $$ [$H $B $T $R]
  intro e out ev
  iintro ⟨H,⟨%d,%facts,D,T⟩,R⟩
  obtain ⟨rfl,rfl,_,_,step,_⟩ := facts
  dsimp only [resume,tail]
  iapply loadLoan (d := d) (next out step) op $$ [$H $D $T $R]

theorem moveNext (api : IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
    (name : m.lookup id = .ok (.loc it.site.loc)) (valid : j < xs.length)
    (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (op atVar : String)
    (next : ∀ out, Changes m out 1 (· = it.site.index.block) →
      iprop(heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc (j+1) ∗ R ⊢
        wp p (.live k vs out) hist Φ)) :
    heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      wp p (.live (.exec (iterAdvance op atVar id) :: k) vs m) hist Φ := by
  let i : Info := ⟨.record iteratorName,.lvalue,op⟩
  let call := Expr.call i Direction.forward.name [iterAddress op atVar id false]
  apply To.wp (Segment.one (t := .live (.eval call :: .drop :: k) vs m) rfl rfl)
  have run := api.move .forward s n xs it.site j γ m (.drop :: k) vs live active valid
    (fun _ _ => phase _ _) room
  iintro ⟨H,B,T,R⟩
  iapply run.nullary (i := i) (iterReceiver active name op atVar false)
    hist Φ R ?_ $$ [$H $B $T $R]
  intro e out ev
  iintro ⟨H,⟨%facts,B,T⟩,R⟩
  obtain ⟨rfl,rfl,_,_,step⟩ := facts
  have drop : To p (.live (.drop :: k) (.loc it.site.loc :: vs) out) (.live k vs out) :=
    Segment.one rfl rfl
  simp only [resume,List.append_nil]
  have last := next out step
  have advance : Direction.forward.next j = j+1 := rfl
  rw [← advance] at last
  iapply drop.wp last $$ [$H $B $T $R]

end Theseus.Library.Ring.Client
