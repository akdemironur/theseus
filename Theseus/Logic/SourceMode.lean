import Theseus.Logic.RefSpec

/-! Refine the actual translated constructs. The operator plan checks
exclude call trees and scalar interleavings. Arithmetic conditions and
the final equalities remain as ordinary Lean propositions. -/
namespace Theseus.Logic.Source

macro "cpp_function" : tactic =>
  `(tactic| refine RefSpec.prove rfl (by decide) rfl ?_)

macro "cpp_read_step" : tactic =>
  `(tactic| first
    | exact Reads.param
    | exact Reads.localInt rfl rfl
    | exact Reads.lit rfl
    | apply Reads.add rfl ⟨rfl,rfl,rfl⟩
    | apply Reads.sub rfl ⟨rfl,rfl,rfl⟩
    | apply Reads.mul rfl ⟨rfl,rfl,rfl⟩)

macro "cpp_read" : tactic => `(tactic| repeat' cpp_read_step)

macro "cpp_store" : tactic =>
  `(tactic| (apply Body.next
             focus
               try apply Updates.block
               first
               | exact Updates.skip
               | apply Updates.inc rfl
               | apply Updates.dec rfl
               | (apply Updates.assign; cpp_read)))

macro "cpp_return" : tactic =>
  `(tactic| first
    | apply Body.retInc rfl
    | apply Body.retPostInc rfl
    | (apply Body.ret; focus cpp_read))

macro "cpp_if " h:ident : tactic =>
  `(tactic| (apply Body.branch
             focus
               first
               | apply Test.lt ⟨rfl,rfl,rfl⟩
               | apply Test.gt ⟨rfl,rfl,rfl⟩
               | apply Test.le ⟨rfl,rfl,rfl⟩
               | apply Test.ge ⟨rfl,rfl,rfl⟩
               all_goals cpp_read
             all_goals try intro $h:ident))

end Theseus.Logic.Source
