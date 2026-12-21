import tests.framework.plan.ExtractionCalls

namespace Theseus.Tests.Extraction
open Framework Framework.Separation Logic Iris Iris.BI
local bi (IProp CppGF)

theorem badIndex : valid (freeze takeOne [3]) takeOne = false := by decide
theorem missingStep : valid (freeze takeBoth [2]) takeBoth = false := by decide
theorem trailingStep : valid (freeze takeOne [2,0]) takeOne = false := by decide
theorem changedOrder : valid (freeze takeBoth [0,1]) takeBoth = false := by decide
theorem stale : valid single swapRest = false := by decide

def duplicate : Separation.Target :=
  ⟨.pair (.leaf left) (.leaf left),.leaf left,.leaf left⟩
def lost : Separation.Target := {takeOne with frame := .leaf left}
def reused : Separation.Target :=
  {takeBoth with requests := .pair (.leaf right) (.leaf right)}
def staleShape : Separation.Target := {takeOne with source := .pair .unit tree}

theorem duplicateId : valid (freeze duplicate [0]) duplicate = false := by decide
theorem lostFrame : valid (freeze lost [2]) lost = false := by decide
theorem requestTwice : valid (freeze reused [2,0]) reused = false := by decide
theorem staleUnit : valid single staleShape = false := by decide
theorem acceptsUnit : valid (freeze staleShape [2]) staleShape = true := by decide

theorem unique : (takeBoth.requests.ids ++ takeBoth.frame.ids).Nodup :=
  (partition (s := double) (p := takeBoth.source) (q := takeBoth.requests)
    (f := takeBoth.frame) (by decide)).distinct

/-- Each failed tactic leaves the original, still-open Take goal.
    A successful proof below does consume the frame exactly once. -/
theorem recovered (A F B : Assertion) : Take iprop(A ∗ F ∗ B) B iprop(A ∗ F) := by
  fail_if_success cpp_take_checked single against swapRest using (swapLinks A F B)
  fail_if_success cpp_take_checked double against takeOne using (oneLinks A F B)
  fail_if_success cpp_take_checked (freeze takeOne [0]) against takeOne using (oneLinks A F B)
  fail_if_success cpp_take_checked single against takeOne using (oneLinks B F A)
  fail_if_success cpp_take_checked single against takeOne using True.intro
  exact manual A F B (.pair (.leaf left) (.leaf middle))

theorem generation (γ : GName) (a : Addr) (x : Int) (g : Nat) (A F : Assertion) :
    Take iprop(A ∗ F ∗ Indexed.integer γ a g x) (Indexed.integer γ a g x) iprop(A ∗ F) := by
  fail_if_success cpp_take_checked single against takeOne using
    (oneLinks A F (Indexed.integer γ a (g+1) x))
  cpp_take_checked single against takeOne using (oneLinks A F (Indexed.integer γ a g x))

def all : Separation.Target :=
  ⟨.pair (.leaf left) (.leaf right),.pair (.leaf right) (.leaf left),.unit⟩

theorem emptyFrame (A B : Assertion) : A ∗ B ⊢ B ∗ A := by
  apply Separation.close (F := iprop(emp))
  · have links : Links (columns A A B) all iprop(A ∗ B) iprop(B ∗ A) iprop(emp) :=
      ⟨.pair (.leaf left) (.leaf right),.pair (.leaf right) (.leaf left),.unit⟩
    cpp_take_checked (freeze all [1,0]) against all using links
  · exact .rfl

end Theseus.Tests.Extraction
