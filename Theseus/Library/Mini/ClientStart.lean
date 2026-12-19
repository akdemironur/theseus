import Theseus.Library.Mini.ClientPlacement

/-! Apply the four declaration rules, carrying the first source and
the vector through later constructors entirely by framing. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI Theseus.Library.Mini.Caller.Placement
local bi (IProp CppGF)
variable {c : Views} {g : File} {a : Input} {p : Program}
  {γ : GName} {k : Code} {w : Word} {Φ : Post}

def starts (p : Program) (c : Views) (γ : GName) (g : File) (a : Input) (k : Code) (Φ : Post) :=
  ∀ d m, Frame c g d none (State.empty (plan g)) m → m.blocks.size ≤ 22 →
    d.first.value = a.x → d.second.value = a.y →
    iprop(heap γ m ∗ c.loan γ d (State.empty (plan g)) Budget.initial ∗ d.sources c γ (plan g) ⊢
      wp p (.live k [] m) [] Φ)

theorem Valid.planIds (ok : Valid g a) :
    g.plan ≠ g.vector ∧ g.plan ≠ g.lhs ∧ g.plan ≠ g.rhs := by
  have h := ok.distinct; simp at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1⟩

theorem declarePlan {f : Fresh} {i : Info} (spec : PlanDeclaration p c.pv)
    (type : i.ty = planTy) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
    (room : f.bs.size+5 ≤ 2^31)
    (next : ∀ m, LocalEffect f m f.planScope → c.pv.live f.plan m →
      heap γ m ∗ c.pv.own γ f.plan Budget.initial ⊢ wp p (.live k [] m) [] Φ) :
    heap γ f.before ⊢ wp p (.live (.exec (LocalPlan.stmt f i) :: k) [] f.before) [] Φ := by
  refine BIBase.Entails.trans (Q := iprop(heap γ f.before ∗ emp)) ?_ ?_
  · iintro H; iframe
  apply Rule.use (spec type nz rt room)
  intro e m events
  iintro ⟨W,⟨%facts,B⟩⟩
  obtain ⟨rfl,rfl,h,live⟩ := facts
  simp only [resume,List.append_nil]
  iapply next m h live $$ [$W $B]

theorem declareLocal {f : Fresh} {i j l : Info} {r : Plan} {n : Int} {R : Assertion}
    (spec : LocalDeclaration p c.lv c.pv) (type : i.ty = trackedTy) (int : j.ty = .int)
    (fits : Fits n) (live : c.pv.live r f.before)
    (name : f.before.lookup r.id = .ok (.loc r.loc)) (ne : r.id ≠ f.id)
    (room : f.bs.size+5 ≤ 2^31)
    (next : ∀ m, LocalEffect f m f.trackedScope → c.pv.live r m →
      c.lv.live m r (f.item n) f.id →
      heap γ m ∗ R ∗ c.pv.own γ r Budget.initial ∗ c.lv.own γ r (f.item n) ⊢
        wp p (.live k [] m) [] Φ) :
    heap γ f.before ∗ R ∗ c.pv.own γ r Budget.initial ⊢
      wp p (.live (.exec (LocalTracked.stmt f i j l r n) :: k) [] f.before) [] Φ := by
  iintro ⟨W,F,B⟩
  iapply spec (γ := γ) (b := Budget.initial) (i := i) (j := j) (l := l)
    (k := k) (vs := []) type int fits live name ne room [] Φ R (fun e m events => by
      iintro ⟨W,⟨%facts,B,T⟩,F⟩
      obtain ⟨rfl,rfl,h,plan,item⟩ := facts
      simp only [resume,List.append_nil]
      iapply next m h plan item $$ [$W $F $B $T]) $$ [$W $B $F]

theorem start (spec : Spec p c) (ok : Valid g a) (next : starts p c γ g a k Φ) :
    heap γ ({} : Memory).enter ⊢
      wp p (.live ((prologue g a).map Instr.exec ++ k) [] ({} : Memory).enter) [] Φ := by
  obtain ⟨neV,neX,neY⟩ := ok.planIds
  let r := plan g
  let begin := initialSite g
  unfold prologue
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  apply declarePlan (c := c) (f := begin) (i := value planTy (g.pos 3 14)) spec.locals.plan
    rfl Nat.one_ne_zero rfl (by change 1+5 ≤ 2^31; decide)
  intro m h1 plan1
  let f := vector g m
  have n1 := h1.size
  have initial : begin.bs.size = 1 := rfl
  have ref : Eval p (variableAt planTy g.plan (g.pos 4 16)) f.destination (.loc r.loc) f.destination := by
    apply Eval.var
    simp [f,vector,Fresh.destination,Fresh.named,Fresh.planScope,Memory.schedule,initialSite,
      Memory.lookup,List.lookup,beq_eq_false_iff_ne.mpr neV]
    rfl
  have sc1 : f.before = m := step1 h1
  have valid1 : c.pv.live r f.before := sc1.symm ▸ plan1
  have call := fun {k} => Constructor.use (k := k) (γ := γ) (f := f) (i := value ty (g.pos 4 14)) (vs := [])
    (R := c.pv.own γ begin.plan Budget.initial) (w := []) (Φ := Φ) spec.construct rfl valid1 ref
    (by change m.blocks.size+6 ≤ 2^31; omega)
  simp only [sc1] at call
  apply call
  intro u h2 plan2 live
  let x := first g m u
  have sc2 : x.before = u := step2 h2
  have n2 : u.blocks.size = m.blocks.size+6 := h2.size
  have nameX : x.before.lookup r.id = .ok (.loc r.loc) := by
    simp [x,first,vector,Fresh.before,Fresh.scheduled,Fresh.named,Fresh.planScope,
      Memory.schedule,initialSite,Memory.lookup,List.lookup,r,plan,Fresh.plan,
      beq_eq_false_iff_ne.mpr neV]
    rfl
  have valid2 : c.pv.live r x.before := sc2.symm ▸ plan2
  have left := fun {k} => declareLocal (c := c) (k := k) (γ := γ) (Φ := Φ) (f := x) (R := c.v.own γ f.site (State.empty r))
    (i := value trackedTy (g.pos 5 11)) (j := value .int (g.pos 5 17))
    (l := place planTy g.argX) spec.locals.source rfl rfl ok.fits.1 valid2 nameX neX
    (by change u.blocks.size+5 ≤ 2^31; omega)
  simp only [sc2] at left
  apply left
  intro v h3 plan3 leftLive
  let y := second g m u v
  have sc3 : y.before = v := step3 h3
  have n3 : v.blocks.size = u.blocks.size+5 := h3.size
  have nameY : y.before.lookup r.id = .ok (.loc r.loc) := by
    simp [y,second,first,vector,Fresh.before,Fresh.trackedScope,Fresh.scheduled,
      Fresh.named,Fresh.planScope,Memory.schedule,initialSite,Memory.lookup,List.lookup,r,plan,
      Fresh.plan,beq_eq_false_iff_ne.mpr neV,beq_eq_false_iff_ne.mpr neX]
    rfl
  have valid3 : c.pv.live r y.before := sc3.symm ▸ plan3
  have right := fun {k} => declareLocal (c := c) (k := k) (γ := γ) (Φ := Φ) (f := y) (R := iprop(c.v.own γ f.site (State.empty r) ∗ c.lv.own γ r (x.item a.x)))
    (i := value trackedTy (g.pos 6 11)) (j := value .int (g.pos 6 18))
    (l := place planTy g.argY) spec.locals.source rfl rfl ok.fits.2.1 valid3 nameY neY
    (by change v.blocks.size+5 ≤ 2^31; omega)
  simp only [sc3] at right
  refine BIBase.Entails.trans ?_ (right ?_)
  · iintro ⟨W,V,B,X⟩
    iframe
  intro out h4 plan4 rightLive
  obtain ⟨done,room⟩ := Placement.frame (c := c) (a := a) h1 h2 h3 h4 live plan4 leftLive rightLive
  have applyLast := next _ _ done room rfl rfl
  unfold Views.loan usingPlan Owners.sources at applyLast
  refine BIBase.Entails.trans ?_ applyLast
  dsimp only [owners,r,f,x,y,second,first,vector,State.empty]
  iintro ⟨W,⟨V,X⟩,B,Y⟩
  iframe

end Theseus.Library.Mini.Caller
