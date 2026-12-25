import Theseus.Library.Ring.ClientStart
import Theseus.Library.Ring.Rvalue

noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI ScalarTemporary
local bi (IProp CppGF)
def literals (file : String) (row : Nat) : List Int → List Stmt
  | [] => []
  | x :: xs =>
    literalPush (loc file row 3) (loc file row 21) "d17" x :: literals file (row+1) xs

variable {p : Program} {V : View} {A : Attachment} {n : Nat} {f : Fresh}
  {m : Memory} {x : Int} {γ : GName} {k : Code} {vs : Stack} {id : String}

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
