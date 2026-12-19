import Theseus.Framework.DialogueTests
import Theseus.Library.Ring.RecoveryContract
import Theseus.Library.Ring.API
import Theseus.Framework.RangeLocals

/-! The automatic span is parameterized by declaration identity and
    capacity. No concrete caller, implementation or previous proof is used. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

def site (u : String) : Automatic.Site := ⟨u,({} : Memory).blocks,{},({} : Memory).scopes⟩
def values (u : String) (n : Nat) := (site u).install (Automatic.Site.active n ∅)
def fresh (u o : String) (n : Nat) : Fresh :=
  ⟨(values u n).blocks,{names := [(u,(site u).addr)],owned := [1]},[{}],o,(site u).addr,0⟩

structure Base (u o : String) (n : Nat) (m : Memory) : Prop where
  scopes : m.scopes = (fresh u o n).scheduled :: (fresh u o n).rest
  covers : ∀ j b, m.blocks[j]? = some (some b) →
    (fresh u o n).owns j ∨ j = 1 ∧ Buffer.Caller.ScalarBlock b

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

theorem Base.receiver (ctx : Base u o n m) :
    m.lookup o = .ok (.loc (fresh u o n).site.loc) := by
  simp [Memory.lookup,ctx.scopes,Fresh.scheduled,fresh,List.lookup]
  rfl

theorem Base.built (made : (fresh u o n).Constructed m) : Base u o n m := by
  refine ⟨made.scopes,?_⟩
  intro j b h
  have bound := (Array.getElem?_eq_some_iff.mp h).choose
  by_cases old : j < (fresh u o n).bs.size
  · rw [made.prior j old] at h
    change j < 2 at old
    have eq : j = 1 := by
      by_cases z : j = 0
      · subst j; cases h
      · omega
    subst j
    have same : some (some (Automatic.Site.active n ∅)) = some (some b) := h
    cases Option.some.inj (Option.some.inj same)
    exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases hi : (fresh u o n).bs.size + 7 ≤ j
  · simp [made.params j hi bound] at h
  by_cases tmp : j = (fresh u o n).bs.size + 1
  · subst j; simp [made.temporary] at h
  left
  unfold Fresh.owns
  omega

theorem range : Range (fresh u o n).before (fresh u o n).base n :=
  ⟨Nat.one_ne_zero,⟨Automatic.Site.active n ∅,rfl,rfl,rfl,by change 0+n ≤ n; omega⟩,rfl⟩

theorem direct : Range.direct (fresh u o n).before (fresh u o n).base := by
  intro b hb
  have same : some (some (Automatic.Site.active n ∅)) = some (some b) := hb
  cases Option.some.inj (Option.some.inj same)
  rfl

end Theseus.Applications.Circular
