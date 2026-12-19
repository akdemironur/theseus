import Theseus.Library.Ring.ClientStart
import Theseus.Library.ScalarTemporary

/-! Caller-side rule for the int&& overload. The operand temporary
is disjoint from the borrowed cells and the six private allocations.
The same public contract applies even if the argument is evaluated first. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI ScalarTemporary
local bi (IProp CppGF)

def literalCall (loc arg id : String) (x : Int) :=
  Expr.call ⟨.void,.prvalue,loc⟩ Overload.rvalue.name [self loc id false,expr arg x]

def literalPush (loc arg id : String) (x : Int) :=
  Stmt.eval (.cleanup ⟨.void,.prvalue,loc⟩ (literalCall loc arg id x))

def literals (file : String) (row : Nat) : List Int → List Stmt
  | [] => []
  | x :: xs =>
    literalPush (loc file row 3) (loc file row 21) "d17" x :: literals file (row+1) xs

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

theorem ordinary (tail : List Stmt) : Object.Ordinary (rest tail) := by
  induction tail with
  | nil => intro m v; rfl
  | cons t ts ih => exact fun m v => ih m v

def expense (n : Nat) : List Int → List Int → Nat
  | _, [] => 0
  | xs, x :: ts => 1 + pushCost n xs + expense n (Model.window n xs x) ts

theorem pushMany (api : Operations p V) (recover : Recover V A)
    (ts xs : List Int) (row : Nat) (file : String) (tail : List Stmt)
    (ctx : Context n m) (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (fits : ∀ x ∈ ts, Fits x) (room : m.blocks.size + expense n xs ts ≤ 2^31)
    (hist : Logic.Word) (Φ : Post)
    (next : ∀ out h, Context n out → A.held (fresh n) out → V.live (fresh n).site n out →
      out.blocks.size = m.blocks.size + expense n xs ts →
      iprop(heap γ out ∗ rights V γ n (ts.foldl (Model.window n) xs) ⊢
        wp p (.live (rest tail) [] out) h Φ)) :
    heap γ m ∗ rights V γ n xs ⊢
      wp p (.live (rest (literals file row ts ++ tail)) [] m) hist Φ := by
  induction ts generalizing m xs row hist with
  | nil => exact next m hist ctx held live rfl
  | cons x ts ih =>
    simp only [expense] at room next
    let commands := literals file (row+1) ts ++ tail
    have call := pushLiteral (γ := γ) (k := rest commands) (vs := []) api recover held live
      ctx.receiver (ordinary _) xs (fits x (by simp)) (by omega) (loc file row 3) (loc file row 21)
    refine call hist Φ (owner γ 1 .auto .int n) ?_
    intro exit mid ev
    iintro ⟨H,⟨%facts,Q⟩,O⟩
    obtain ⟨rfl,rfl,live',held',change⟩ := facts
    have size := change.size
    have run := ih (Model.window n xs x) (row+1) (ctx.after change) held' live'
      (fun y hy => fits y (by simp [hy])) (by omega) (hist ++ pushEvents (active m x) n xs)
      (fun out h c a l sz => next out h c a l (by omega))
    dsimp only [resume]
    unfold rights at run
    iapply run $$ [$H $Q $O]

end Theseus.Library.Ring.Client
