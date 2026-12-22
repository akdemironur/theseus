import PublicCalls
import Theseus.Framework.ScalarCall

/-! Connect the scalar proof language to a framed, single-argument public invocation.
    An empty view uses no caller element. The layout equation rules out an extra
    argument or pointer. The caller keeps all its storage, including retired slots. -/
noncomputable section
namespace PublicCalls
open Theseus Theseus.Framework.Buffer Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem scalarProvider {p : Program} {name : String} {x : Int}
    {layout : Scalar.Layout Int} {domain : List Int → Int → Prop}
    {cost : Nat → Nat} {answer : List Int → Int → Int}
    (run : Scalar.Contract p name layout domain cost answer)
    (valid : domain [] x)
    (args : (layout ⟨0,0⟩ 0 x).map Scalar.Arg.value = [.num x]) :
    Contract p name x ⟨answer [] x,cost 0,fun _ => []⟩ := by
  intro m γ k vs runtime nz room _ i order stack gathered
  let c : Scalar.View := ⟨m,⟨0,0⟩,[],runtime,Nat.pos_of_ne_zero nz,by simp⟩
  rw [← args] at gathered
  obtain ⟨_,out,f,path⟩ := run c x valid room i k vs order stack gathered
  have preserved (j) (lt : j < m.blocks.size) : out.blocks[j]? = m.blocks[j]? :=
    (f.same j lt).symm
  have changed : Changes m out (cost 0) (fun _ => False) := by
    refine ⟨f.scopes,f.size,?_,?_,?_,fun j lt _ => preserved j lt⟩
    · intro j lo hi
      simpa using f.cover j lo hi
    · intro j absent
      exact (preserved j (Array.getElem?_eq_some_iff.mp absent).choose).trans absent
    · intro j b live
      exact ⟨b.cells,(preserved j (Array.getElem?_eq_some_iff.mp live).choose).trans live⟩
  refine Rule.lift (out := out) (exit := .value (.num (answer [] x))) path ?_
  have auth : heap γ m ⊢ heap γ out := f.restore
  dsimp only [Result.post]
  iintro ⟨W,_⟩
  ihave W := auth $$ W
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed⟩

#print axioms scalarProvider
end PublicCalls
