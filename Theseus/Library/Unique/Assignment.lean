import Theseus.Library.Unique.TransferStep

/-! The non-aliasing path through operator=, including both nested calls,
the return of *this by reference, and retirement of the outer call frame. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {m : Memory} {s d : Site} {p : Program} {q r : Point} {k : Code} {vs : Stack}
  {i : Info} {order : List Nat} {stack : Stack}

private theorem result_after (h : Ready m s r) :
    let mid := Method.padded (localMem s (moved d) m) 4
    Eval p Source.result mid (.loc s.loc) mid := by
  intro mid
  have left : Ready mid s r := (h.local_ready (a := s) (arg := moved d)).padded 4
  have receiver : Receiver mid s := by
    refine ⟨⟨m.blocks.size,0⟩,?_,?_⟩
    · rfl
    have lt : m.blocks.size < (localMem s (moved d) m).blocks.size := by
      change m.blocks.size < (branchMem s d m).blocks.size
      rw [branch_size]
      omega
    have ptr : mid.blocks[m.blocks.size]? = some (some (Method.self cls s.loc)) := by
      refine (Object.holes_at lt 4).trans ?_
      simp [localMem,Method.body,Method.frame,Method.Arg.attach,moved,Memory.enter]
    simp only [Memory.load,Memory.element,Memory.storageAt,h.nz,ptr,↓reduceIte]
    rfl
  exact Eval.dereference (receiver.self _) left.layout.active.designate

theorem assign (link : Header.Linked library p) (dst : Ready m s q) (src : Ready m d r)
    (ne : s.root ≠ d.root) (apart : ∀ j, q = some j → r ≠ some j)
    (hd : gather order stack = ([.ptr s.loc,.loc d.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 5 ≤ 2^31) :
    To p (.live (.invoke i assignName order :: k) stack m)
      (.live k (.loc s.loc :: vs) (assignMem m s d q r)) := by
  refine (assign_start link dst src hd phase (by omega)).trans ?_
  have guard := different (p := p) dst src
  rw [bne_iff_ne.mpr ne] at guard
  refine (guard _ _).trans ((To.choose (b := true) rfl).trans ?_)
  refine Arguments.block.trans ?_
  let tail := Instr.leave :: .exec (.ret (some Source.result)) :: exitCode assignName ty k
  have ordinary : Object.Ordinary tail := fun m v => phase m v
  refine (transfer link dst src ne ordinary space).trans ?_
  let after := movedMem m s d q r
  have ready : Ready after s r := adopted_ready (dst.frame src.layout ne r none)
    (src.target.update src.layout r none) apart
  refine (To.leave rfl).trans ?_
  refine (Arguments.ret (result_after (d := d) ready)).trans ?_
  refine (Arguments.jumpScope rfl).trans ?_
  exact finish_padded (n := 4) (arg := moved d) rfl

end Theseus.Library.Unique
