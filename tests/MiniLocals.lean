import Theseus.Library.Mini.LocalDestroy
import Theseus.Library.Mini.Links

open Theseus Theseus.Logic Theseus.Library Theseus.Library.Mini

example {f : Fresh} (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (space : f.bs.size+5 ≤ 2^31) (i : Info) (ty : i.ty = planTy) :
    ∃ out, Exec program (LocalPlan.stmt f i) f.before out ∧
      PlanAt out f.plan Budget.initial ∧ LocalEffect f out f.planScope :=
  LocalPlan.construct linked nz rt space i ty

-- A local object registers one exit, then gives back its three blocks.
-- Its two private parameters and the destructor receiver are also dead.
example {f : Fresh} {r : Plan} {b : Budget} (plan : PlanAt f.before r b) (legal : b.Legal)
    (name : f.before.lookup r.id = .ok (.loc r.loc)) (ne : r.id ≠ f.id)
    (space : f.bs.size+6 ≤ 2^31) (i j k : Info) (ty : i.ty = trackedTy)
    (int : j.ty = .int) (n : Int) (fits : Fits n) (rest : Code) (vs : Stack) :
    ∃ mid out, Exec program (LocalTracked.stmt f i j k r n) f.before mid ∧
      mid.scopes = f.trackedScope :: f.rest ∧
      Segment program (.live (.destroy trackedDtorName (.loc f.site.loc) :: rest) vs mid)
        (.live rest vs out) [.entered ⟨f.site.loc,0,trackedDtorName⟩] ∧
      PlanAt out r b.record ∧ out.blocks.size = f.bs.size+6 ∧
      ∀ a, f.bs.size ≤ a → a < f.bs.size+6 → out.blocks[a]? = some none := by
  obtain ⟨mid,start,item,e⟩ := LocalTracked.construct linked plan name ne (by omega)
    i j k ty int n fits
  have prior : PlanAt mid r b := plan.transport (fun a _ lt => e.other a lt) e.runtime
  have bound : r.root+3 < f.bs.size :=
    (Array.getElem?_eq_some_iff.mp plan.destroyed.present).choose
  have separate : ∀ a, (f.item n).owns a → ¬r.owns a := by
    simp only [Item.owns,Plan.owns,Fresh.item]
    omega
  obtain ⟨out,finish,post,_,size,hole,dead,keep⟩ :=
    LocalTracked.destroy (k := rest) (vs := vs) linked item prior separate legal
      (by rw [e.size]; omega)
  refine ⟨mid,out,start,e.scopes,finish,post,by rw [size,e.size],?_⟩
  intro a lo hi
  rw [e.size] at hole
  by_cases owned : (f.item n).owns a
  · exact dead a owned
  have outside := owned
  simp only [Item.owns,Fresh.item] at outside
  by_cases last : a = f.bs.size+5
  · exact last.symm ▸ hole
  rw [keep _ (by rw [e.size]; omega) owned (by unfold Plan.owns; omega)]
  rcases (show a = f.bs.size+3 ∨ a = f.bs.size+4 by omega) with rfl | rfl
  · exact e.extra rfl
  · exact e.retired
