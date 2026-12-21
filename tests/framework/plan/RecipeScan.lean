import Theseus.Framework.Reconstruction
import tests.framework.JointLoop

noncomputable section
namespace Theseus.Tests.JointSearch
open Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {p : Program} {w : Window D} {m : Memory}
  {xs : List Int} {γ : GName} {k : Code} {vs : Stack}

theorem plannedInvoke (link : Header.Linked library p) (inputs : Inputs w m)
    (length : w.first + xs.length = w.last) (phase : Object.Ordinary k)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31) :
    Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs)) := by
  cpp_reconstruct against (Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs)))
  | [] 1 =>
    intro info order stack gathered
    apply Rule.inspect (suffix inputs length)
  | [0] 1 =>
    intro data
    have checked := originalAt (instantiated link .int4)
    have fresh := checked.shape.locals .object
    have room : m.blocks.size + 4 ≤ 2^31 := by
      simp only [Mode.room,Mode.width,Mode.extra] at space
      omega
    let ops := Objects.dictionary checked Selection.int4.layout inputs fresh room
    let P := values γ w w.first xs
    have enter := (launch (i := info) (k := k) inputs fresh (checked.search .object) gathered).trans
      (ops.start k vs)
  | [0,0] 1 =>
    have path := (laws (γ := γ) ops P link).rule (start ops P data space)
      (exit := fun i => .value (.num i)) (tail := tail D locs .object k)
      (entryWord := []) (returnWord := []) (k := k) (vs := vs) phase enter
      (leave ops P link)
    apply Rule.consequence path (.rfl)
  | [0,0,0] 1 =>
    intro e out word
    apply exists_elim
    intro z
    apply Take.pureLeft
    rintro ⟨done,rfl,rfl,rfl⟩
  | [0,0,0,0] 0 =>
    have count : (model ops P).finalCount z = Mode.slots .object w.key xs := by
      rw [done.count]
      change 4 + (0 + (model ops P).cost w.first xs) = _
      rw [Nat.zero_add,agrees ops P w.first xs]
      rfl
    rw [JointLoop.Model.returned,count]
    unfold retained
    exact sep_intro_emp_valid_left (pure_intro ⟨rfl,rfl,rfl⟩) .rfl

end Theseus.Tests.JointSearch
