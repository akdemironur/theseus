import Theseus.Library.RefArray.ObjectStart

/-! Instantiate the local-constructor rules of the unchanged upstream
element implementation. Earlier holes stay retired and the three
non-overlapping object footprints cover every live block. -/
namespace Theseus.Library.RefArray.Caller.Objects
open Logic Logic.Indexed Mini

variable {g : File} {l : Locations} {a b : Int} {p : Program}

theorem start (link : Header.Linked Mini.library p) (req : Conditions g l a b) :
    ∃ f x y, x.value = a ∧ y.value = b ∧ Context g (resource l) f x y ∧
      ∀ k, To p (.live ((pre g l a b).map Instr.exec ++ k) [] ({} : Memory).enter)
        (.live k [] f.data.before) := by
  let q := resource l
  obtain ⟨m,runPlan,budget,planDone⟩ := LocalPlan.construct (f := plan l) link
    Nat.one_ne_zero rfl (by change 1+5 ≤ 2^31; decide) ⟨planTy,.prvalue,l.plan⟩ rfl
  let u := first g q m
  let x := u.item a
  have one : u.before = m := by
    have sc : m.scopes = planScope q :: [{}] := by rw [planDone.scopes,plan_layout]; rfl
    simp only [u,first,Fresh.before,sc.symm]
  have size₁ := planDone.size
  have start : (plan l).bs.size = 1 := rfl
  have name₁ : u.before.lookup q.id = .ok (.loc q.loc) := by
    simp [u,first,Fresh.before,planScope,Memory.lookup,List.lookup]
    rfl
  have prior₁ : PlanAt u.before q Budget.initial := one.symm ▸ budget
  obtain ⟨mid,runFirst,itemX,firstDone⟩ := LocalTracked.construct link prior₁ name₁ req.name.1
    (by change m.blocks.size+5 ≤ 2^31; omega)
    ⟨trackedTy,.prvalue,l.ctorX⟩ ⟨.int,.prvalue,g.literalX⟩
    ⟨planTy,.lvalue,l.refX⟩ rfl rfl a req.fits.1
  let v := second g q x mid
  let y := v.item b
  have order : q.root < x.root := by change (plan l).bs.size < m.blocks.size; omega
  have two : v.before = mid := by
    have sc : mid.scopes = oneScope g q x :: [{}] := by
      rw [firstDone.scopes,first_layout (q := q) (a := a) order]
      rfl
    simp only [v,second,Fresh.before,sc.symm]
  have name₂ : v.before.lookup q.id = .ok (.loc q.loc) := by
    have ne : q.id ≠ g.lhs := req.name.1
    simp [v,second,Fresh.before,oneScope,Memory.lookup,List.lookup,beq_eq_false_iff_ne.mpr ne]
    rfl
  have carry₁ : PlanAt mid q Budget.initial := prior₁.transport
    (fun j _ lt => firstDone.other j lt) firstDone.runtime
  have prior₂ : PlanAt v.before q Budget.initial := two.symm ▸ carry₁
  have size₂ : mid.blocks.size = m.blocks.size+5 := firstDone.size
  obtain ⟨out,runSecond,itemY,secondDone⟩ := LocalTracked.construct link prior₂ name₂ req.name.2
    (by change mid.blocks.size+5 ≤ 2^31; omega)
    ⟨trackedTy,.prvalue,l.ctorY⟩ ⟨.int,.prvalue,g.literalY⟩
    ⟨planTy,.lvalue,l.refY⟩ rfl rfl b req.fits.2
  let f := g.localAt out.blocks (scope g q x y)
  have size₃ : out.blocks.size = mid.blocks.size+5 := secondDone.size
  have three : f.data.before = out := by
    have sc : out.scopes = scope g q x y :: [{}] := by
      rw [secondDone.scopes,second_layout (b := b) order (by change m.blocks.size < mid.blocks.size; omega)]
      rfl
    simp only [f,File.localAt,Automatic.Site.before,sc.symm]
  have carry₂ : PlanAt out q Budget.initial := prior₂.transport
    (fun j _ lt => secondDone.other j lt) secondDone.runtime
  have left : LocalItem out q x g.lhs := itemX.transport
    (fun j _ lt => secondDone.other j lt) secondDone.runtime
  refine ⟨f,x,y,rfl,rfl,⟨?_,⟨rfl,rfl⟩,rfl,rfl,three.symm ▸ carry₂,three.symm ▸ left,
    three.symm ▸ itemY,?_,?_⟩,?_⟩
  · change (plan l).bs.size+3 < m.blocks.size ∧ m.blocks.size+2 < mid.blocks.size ∧
      mid.blocks.size+2 < out.blocks.size
    omega
  · intro j c present
    rcases cover_local (a := b) secondDone present with here|prior
    · exact .inr (.inr here)
    rcases cover_local (a := a) firstDone prior with here|prior
    · exact .inr (.inl here)
    exact .inl (cover_plan planDone prior)
  · change out.blocks.size + 3 + g.tail.cost + 2 ≤ 2^31
    have := req.room
    omega
  · intro k
    rw [three]
    rw [one] at runFirst
    rw [two] at runSecond
    exact (runPlan _ _).trans ((runFirst _ _).trans (runSecond k []))

end Theseus.Library.RefArray.Caller.Objects
