import StrideSchedule

/-! Project selected guard reads and all block changes from the linked call
    on the same before and after stores. The initial and terminal checks are
    both included. These are physical summaries, not instruction counts. -/
namespace Theseus.Tests.StrideSchedule
open Logic Logic.Indexed Framework.Physical StrideSource
open InferStride PropagationStride Templates PropagationCases

theorem physicalCall {p : Program} {d : Domain} {m : Memory} {k : Code} {vs args : Stack}
    {i : Info} {order : List Nat} (arm : Facts .stride) (link : Header.Linked program p)
    (s : Slots d d.initial m) (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k)
    (given : gather order args = ([.loc d.cursor,.loc d.target],vs)) :
    ∃ out, To p (.live (.invoke i strideDecl.key order :: k) args m)
        (.live k (.num (answer d) :: vs) out) ∧ Slots d (answer d) out ∧
      Edits m out (script d ((length d + 2)/3)) ∧ PropagationStride.Frame d m out := by
  have ordinary : Object.Ordinary (rest k) := phase
  obtain ⟨mid,_,⟨out,rfl,finish,history⟩,_,_,path⟩ :=
    walk (vs := vs) link arm ledger s room ordinary
  exact ⟨out,(enter (i := i) (k := k) link s given).trans (path.trans (leave finish)),
    finish,history,ledger.finish history⟩

theorem needLastCheck (d : Domain) (n : Nat) :
    (reads (script d n)).length ≠ 2*n := by
  rw [(accounting d n).2.1]
  omega

#print axioms physicalCall
#print axioms needLastCheck
end Theseus.Tests.StrideSchedule
