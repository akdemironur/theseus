import Theseus.Applications.CircularRegisters

/-! Abstract register state can be threaded through successive named
    traversals. No specific result, list length or weight is prescribed. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

open Library.Ring.Client (iterTest iterRead iterAdvance readAt compareEnd moveNext)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {n budget : Nat} {xs : List Int} {u o wId zId l : String} {w z answer : Int} {ss : List Stmt}

theorem registerReturn (api : Spec p V A) (recover : Recover V A) (correct : z = answer) :
    WithPair p V A u o wId zId n xs w z budget [localReturn l zId] answer := by
  subst answer
  intro γ m hist a b locals held live sz
  have actions := localActions (ids := [b,a]) locals.listing held (by
    intro i h
    simp at h
    rcases h with rfl|rfl
    · exact locals.result
    · exact locals.weight)
  let mid := Dynamic.released m b
  let last := Dynamic.released mid a
  have left := locals.weight.other locals.diff
  have pending : Pending u o n last := by
    refine ((locals.covers.retire locals.result).retire left).pending ⟨names u o wId zId a b,[b,a],locals.listing,?_⟩
    intro i h
    simp at h
    rcases h with rfl|rfl
    · exact (Dynamic.released_other _ (Ne.symm locals.diff)).trans
        (Dynamic.released_at locals.result.active.choose_spec.1)
    · exact Dynamic.released_at left.active.choose_spec.1
  obtain ⟨held',live'⟩ := locals.result.keepRing recover held live
  obtain ⟨held'',live''⟩ := left.keepRing recover held' live'
  have endScope := destroy (γ := γ) (xs := xs) (hist := hist) (answer := z) api pending held'' live''
  have dropResult := Scalar.release (γ := γ) (x := z) locals.result (V.range live).runtime
  have dropWeight := Scalar.release (γ := γ) (x := w) left (V.range live').runtime
  unfold rights at endScope
  unfold ownedInt at dropResult dropWeight
  unfold registers storage
  iintro ⟨H,B,⟨W,Z⟩,O,D,E⟩
  ihave %fact := Indexed.agreement $$ [$H $Z]
  obtain ⟨block,slot⟩ := fact
  have path : To p (.live (code [localReturn l zId]) [] m) (.live destroyCode [.num z] last) :=
    (returnValue locals.resultName slot l).trans
      ((localLeave actions z).trans (locals.result.leave.trans left.leave))
  iapply path.wp wp_update
  imod dropResult $$ [$H $E $Z] with H
  imod dropWeight $$ [$H $D $W] with H
  imodintro
  iapply endScope $$ [$H $B $O]

theorem visit {it beginPos left testOp right stepOp stepArg dest factor star elem inc incArg : String}
    (api : Iterators p V I L) (recover : Recover V A) (method : isMethod p unequalName = true)
    (distinct : o ≠ it) (away : wId ≠ it) (freshId : zId ≠ it)
    (ok : Sum w z xs (xs.foldl update (w,z)).1 (xs.foldl update (w,z)).2)
    (room : budget + (7+(21*xs.length+10)) ≤ 2^31)
    (next : WithPair p V A u o wId zId n xs (xs.foldl update (w,z)).1
      (xs.foldl update (w,z)).2 (budget+(7+(21*xs.length+10))) ss answer) :
    WithPair p V A u o wId zId n xs w z budget
      (traversal ⟨u,o,wId,zId,it,beginPos,left,testOp,right,stepOp,stepArg,dest,factor,star,elem,inc,incArg⟩ :: ss)
      answer := by
  intro γ m hist a b locals held live size
  subst budget
  let f : Scan := ⟨u,o,wId,zId,it,beginPos,left,testOp,right,stepOp,stepArg,dest,factor,star,elem,inc,incArg⟩
  refine foldAll (k := code ss) api recover method f ⟨distinct,away,freshId⟩
    (ordinary ss) held live locals.ring locals.weightName locals.resultName ok room ?_
  intro out h change
  have current := A.changed held change
  have active := recover current (change.range (V.range live)) (V.capacity live).1 (V.capacity live).2
  exact next γ out h a b (locals.after change) current active change.size

end Theseus.Applications.Circular.Loops
