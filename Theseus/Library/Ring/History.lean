import Theseus.Library.Ring.ClientCleanup
import Theseus.Library.Ring.LiteralPush

/-! A symbolic client for any positive stack capacity and any
representable sequence of nonnegative literals within the allocation
budget. Return the oldest value in the current sliding window. -/
noncomputable section
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def returnOldest (file : String) (line : Nat) : Stmt :=
  .ret (some (pop (loc file line 10) "d17"))

def history (file : String) (ts : List Int) : List Stmt :=
  literals file 6 ts ++ [returnOldest file (6 + ts.length)]

variable {p : Program} {V : View} {A : Attachment} {n : Nat} {m : Memory}
  {γ : GName} {answer : Int} {file : String} {ts xs : List Int}

theorem finalPop (api : Spec p V A) (ctx : Context n m) (held : A.held (fresh n) m)
    (live : V.live (fresh n).site n m) (room : m.blocks.size + 12 ≤ 2^31)
    (file : String) (line : Nat) (hist : Logic.Word) :
    heap γ m ∗ rights V γ n (answer :: xs) ⊢
      wp p (.live (rest [returnOldest file line]) [] m) hist (post answer) := by
  let call := pop (loc file line 10) "d17"
  have ret : To p (.live (rest [returnOldest file line]) [] m)
      (.live (.eval call :: returning) [] m) := Segment.one rfl rfl
  apply ret.wp
  have run := remove (γ := γ) (x := answer) (k := returning) (vs := []) api.toOperations
    live ctx.receiver (fun _ _ => rfl) room xs (loc file line 10)
  refine run hist (post answer) (owner γ 1 .auto .int n) ?_
  intro e out ev
  dsimp only [View.afterPop]
  iintro ⟨H,⟨%facts,B⟩,A⟩
  obtain ⟨rfl,rfl,live',step⟩ := facts
  dsimp only [resume]
  have secured := finish (γ := γ) (xs := xs) (answer := answer)
    (hist := hist ++ Pop.events m) api (ctx.after step) (A.changed held step) live'
  unfold rights at secured
  iapply secured $$ [$H $B $A]

theorem verifyHistory (api : Spec p V A) (recover : Recover V A)
    (entry : Entry p file n (history file ts)) (pos : 0 < n) (size : n ≤ 2^30)
    (fits : ∀ x ∈ ts, Fits x) (room : 12 + expense n [] ts + 12 ≤ 2^31)
    (expected : ts.foldl (Model.window n) [] = answer :: xs) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  apply start api entry pos size
  intro γ m ctx held live sz
  refine pushMany api.toOperations recover ts [] 6 file [returnOldest file (6 + ts.length)]
    ctx held live fits (by omega) (fresh n).events (post answer) ?_
  intro out h ctx' held' live' consumed
  rw [expected]
  exact finalPop api ctx' held' live' (by omega) file _ h

end Theseus.Library.Ring.Client
