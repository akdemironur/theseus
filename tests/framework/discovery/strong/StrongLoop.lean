import Theseus.Framework.DiscoverLoop
import Theseus.Framework.ScalarCall

/-! A guard can stop a read-only loop at any rank. Each active iteration
    must decrease the chosen well-founded measure. All states retain the
    input view and the same caller prefix. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic Logic.Indexed

variable {p : Program} {c : View} {ρ : Env} {n : Nat}
  {Q : Env → Nat → Prop} {ss : List Stmt}

theorem Run.discover {α β : Type} {test : Expr} {step : Stmt} [WellFoundedRelation β]
    (ann : Discovery α β) (start : α) (initial : ann.valid start)
    (locals : ρ = fill (ann.locals start) ρ) (cost : n = ann.slots start)
    (guard : ∀ s, ann.valid s → Reads p c (fill (ann.locals s) ρ)
      test (boolean (@decide (ann.active s) (ann.dec s))))
    (body : ∀ s, ann.valid s → ann.active s →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) [step]
        (fun ρ' t => ∃ u, ann.valid u ∧ WellFoundedRelation.rel (ann.rank u) (ann.rank s) ∧
          ρ' = fill (ann.locals u) ρ ∧ t = ann.slots u))
    (exit : ∀ s, ann.valid s → ¬ ann.active s →
      Run p c (fill (ann.locals s) ρ) (ann.slots s) ss Q) :
    Run p c ρ n (.loop test step .skip true :: ss) Q := by
  intro cur k vs f
  let tail := ss.map Instr.exec ++ k
  have go (s : α) (cur : Memory) (valid : ann.valid s)
      (frame : StateAt c cur (ann.slots s) (fill (ann.locals s) ρ)) :
      ∃ out ρ' t, Q ρ' t ∧ StateAt c out t ρ' ∧
        To p (.live (loopTest test step .skip ++ tail) vs cur) (.live k vs out) := by
    induction s using (InvImage.wf ann.rank WellFoundedRelation.wf).induction generalizing cur with
    | h s ih =>
      have check := (guard s valid).eval frame
      letI := ann.dec s
      by_cases active : ann.active s
      · obtain ⟨mid,_,_,⟨u,v,smaller,rfl,rfl⟩,g,path⟩ :=
          body s valid active cur (.again test step .skip :: tail) vs frame
        obtain ⟨_,_,_,q,g',rest⟩ := ih u smaller mid v g
        rw [decide_eq_true active] at check
        refine ⟨_,_,_,q,g',(check _ _).trans ?_⟩
        refine (To.choose (b := true) rfl).trans (path.trans ?_)
        refine To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs mid)
          rfl rfl ?_
        exact (Exec.skip _ _).trans rest
      · obtain ⟨_,_,_,q,g,path⟩ := exit s valid active cur k vs frame
        rw [decide_eq_false active] at check
        refine ⟨_,_,_,q,g,(check _ _).trans ?_⟩
        exact (To.choose (b := false) rfl).trans path
  rw [locals,cost] at f
  obtain ⟨_,_,_,q,g,path⟩ := go start cur initial f
  exact ⟨_,_,_,q,g,To.step rfl rfl path⟩

theorem Run.decrease {p : Program} {c : View} {ρ : Env} {id : String}
    {d : Binding} {x : Int} {i h : Info} {n : Nat} {ss : List Stmt}
    {Q : Env → Nat → Prop} (hit : resolve ρ id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x-1))
    (rest : Run p c (assign ρ d.pos (.num (x-1))) n ss Q) :
    Run p c ρ n (.eval (.unary i "--" false (.var h id)) :: ss) Q := by
  refine prepend ?_ rest
  intro cur f
  have typed : Shape d.ty (.num x) := by rw [ty]; trivial
  let slot := f.slot hit old typed
  exact ⟨_,Exec.discard (Eval.dec (post := false) (Eval.var (f.lookup hit)) result slot.modifiable
    (slot.load (by intro h; cases h)) room (f.scalarWrite hit old typed _)),
    f.save (List.mem_of_find?_eq_some hit) _⟩

end Theseus.Framework.Buffer.Scalar
