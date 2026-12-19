import Theseus.Applications.CircularRead
import Theseus.Library.ScalarTemporary

/-! Materialize and retire an rvalue operand around a possibly
    overwriting call. The receiver is available on either side of
    materialization. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (self receiver)
local bi (IProp CppGF)

open ScalarTemporary

def literalCall (loc arg id : String) (x : Int) :=
  Expr.call ⟨.void,.prvalue,loc⟩ Overload.rvalue.name [self loc id false,expr arg x]

def literalPush (loc arg id : String) (x : Int) :=
  Stmt.eval (.cleanup ⟨.void,.prvalue,loc⟩ (literalCall loc arg id x))

variable {p : Program} {V : View} {A : Attachment} {n : Nat} {f : Fresh}
  {m : Memory} {x : Int} {γ : GName} {k : Code} {vs : Stack} {id : String}

theorem outside (held : A.held f m) (live : V.live f.site n m) :
    f.site.outside (addr m) := by
  have bound := A.bound held
  obtain ⟨b,hb,_⟩ := (V.range live).allocated
  have base : f.base.block < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).choose
  simp only [Site.outside,addr,Fresh.site,Fresh.atSlot]
  omega

theorem callLiteral (api : Operations p V) (held : A.held f m) (live : V.live f.site n m)
    (name : m.lookup id = .ok (.loc f.site.loc)) (phase : Object.Ordinary k) (xs : List Int)
    (fit : Fits x) (room : m.blocks.size + 1 + pushCost n xs ≤ 2^31) (loc arg : String) :
    Rule γ p (.live (.eval (literalCall loc arg id x) :: k) vs m.enter) m.enter
      (V.own f.site n γ xs) k vs (fun e out ev => iprop(
        V.afterPush f.site n γ xs (addr m) 0 x (active m x) e out ev ∗
        owner γ m.blocks.size .auto .int 1)) := by
  have rt := (V.range live).runtime
  have bound := A.bound held
  have first := V.extend (out := m.enter) live (fun _ _ => rfl) rt
  have last := V.extend (out := active m x) live (old x) rt
  have call := api.push .rvalue f.site n xs (addr m) 0 x γ (active m x) k vs last
    (outside held live) phase (by simpa [active] using room)
  refine Invocation.unary_change (self := self loc id false) (arg := expr arg x)
    (P := iprop((V.own f.site n γ xs ∗ integer γ (addr m) 0 x) ∗
      owner γ m.blocks.size .auto .int 1)) ?_
    (receiver first name loc false) (receiver last name loc false)
    (eval arg fit (by omega)) ?_
  · intro i order stack hd
    exact (call i order stack hd).frame _
  · have back : heap γ m.enter ⊢ heap γ m := heap.transport (fun _ _ h => h) rt
    iintro ⟨H,X⟩
    ihave H := back $$ H
    imod issue x (by omega : m.blocks.size ≠ 0) rt $$ H with ⟨H,O,I⟩
    imodintro
    iframe

theorem pushLiteral (api : Operations p V) (recover : Recover V A)
    (held : A.held f m) (live : V.live f.site n m) (name : m.lookup id = .ok (.loc f.site.loc))
    (phase : Object.Ordinary k) (xs : List Int) (fit : Fits x)
    (room : m.blocks.size + 1 + pushCost n xs ≤ 2^31) (loc arg : String) :
    Rule γ p (.live (.exec (literalPush loc arg id x) :: k) vs m) m
      (V.own f.site n γ xs) k vs (fun e out ev => iprop(
        ⌜e = .fall ∧ ev = pushEvents (active m x) n xs ∧ V.live f.site n out ∧
          A.held f out ∧ Changes m out (1+pushCost n xs) (pushWrites f.site n xs)⌝ ∗
        V.own f.site n γ (Model.window n xs x))) := by
  intro hist post R next
  let tail := Instr.leave :: .drop :: k
  let call := literalCall loc arg id x
  apply To.wp (Segment.one (t := .live (.eval (.cleanup ⟨.void,.prvalue,loc⟩ call) ::
    .drop :: k) vs m) rfl rfl)
  apply To.wp (Segment.one (t := .live (.eval call :: tail) vs m.enter) rfl rfl)
  have run := callLiteral (γ := γ) (k := tail) (vs := vs)
    api held live name (fun m v => phase m v) xs fit room loc arg
  have enter : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) (V.range live).runtime
  refine BIBase.Entails.trans ?_ (run hist post R ?_)
  · iintro ⟨H,Q,R⟩
    ihave H := enter $$ H
    iframe
  intro e mid ev
  dsimp only [View.afterPush]
  iintro ⟨H,⟨⟨%facts,Q,I⟩,O⟩,R⟩
  obtain ⟨rfl,rfl,_,step⟩ := facts
  have effect := changed step
  have held' := A.changed held effect
  have live' := recover held' (effect.range (V.range live)) (V.capacity live).1 (V.capacity live).2
  have cleanup : To p (.live tail (.unit :: vs) mid) (.live k vs (clear m mid)) :=
    (ScalarTemporary.leave step).trans (Segment.one rfl rfl)
  dsimp only [resume]
  iapply cleanup.wp wp_update
  have bound := A.bound held
  imod retire step (by omega) (V.range live).runtime $$ [$H $O $I] with H
  imodintro
  have last := next .fall (clear m mid) (pushEvents (active m x) n xs)
  dsimp only [resume] at last
  iapply last
  iframe
  ipureintro
  exact ⟨rfl,rfl,live',held',effect⟩

theorem materialize {u o l q : String} (api : Operations p V) (recover : Recover V A)
    {xs : List Int} (fit : Fits x) :
    Do p (focus V A u o n) xs (literalPush l q o x)
      (Model.window n xs x) (1+pushCost n xs) := by
  intro γ m k vs ready phase room hist Φ R next
  change Ready V A u o n m at ready
  dsimp only [focus] at next ⊢
  refine pushLiteral api recover ready.held ready.live ready.name phase xs fit
    (by omega) l q hist Φ R ?_
  intro e out ev
  iintro ⟨H,⟨%facts,Q⟩,R⟩
  obtain ⟨rfl,rfl,live,_,step⟩ := facts
  dsimp only [resume]
  iapply next out _ (ready.after live step) (step.widen (fun _ _ => trivial)) $$ [$H $Q $R]

end Theseus.Applications.Circular
