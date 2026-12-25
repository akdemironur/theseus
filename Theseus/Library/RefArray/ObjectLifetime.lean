import Theseus.Library.RefArray.ObjectStart
import Theseus.Library.Mini.LocalDestroy
import Theseus.Library.Mini.Members
import Theseus.Library.EmptyScope

/-! Instantiate the local-constructor rules of the unchanged upstream
element implementation. Earlier holes stay retired and the three
non-overlapping object footprints cover every live block. -/
namespace Theseus.Library.RefArray.Caller.Objects
open Logic Logic.Indexed Mini

variable {g : File} {l : Locations} {a b : Int} {p : Program} {f : Local} {q : Plan} {x y : Item}
  {d : Template} {mid : List Bool} {choice : Bool}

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

/-! Objects leave in reverse order after the pointer slots expire.
The two destructor entries and complete storage retirement hold even
when both values compare equal or multiple slots refer to one object. -/
private theorem remove {m out : Memory} {F : Nat → Prop}
    (size : out.blocks.size = m.blocks.size+1)
    (tail : out.blocks[m.blocks.size]? = some none)
    (freed : ∀ j, x.owns j → out.blocks[j]? = some none)
    (same : ∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?)
    (cover : ∀ j b, m.blocks[j]? = some (some b) → q.owns j ∨ x.owns j ∨ F j) :
    ∀ j b, out.blocks[j]? = some (some b) → q.owns j ∨ F j := by
  intro j c live
  by_cases plan : q.owns j
  · exact .inl plan
  by_cases gone : x.owns j
  · cases (freed _ gone).symm.trans live
  have prior : j < m.blocks.size := by
    have := (Array.getElem?_eq_some_iff.mp live).choose
    apply Nat.lt_of_not_ge
    intro bad
    rw [show j = m.blocks.size by omega,tail] at live
    cases live
  rw [same _ prior gone plan] at live
  exact .inr (((cover _ _ live).resolve_left plan).resolve_left gone)

private theorem remaining {m out : Memory} (change : Reclaim m out 0 q.owns q.owns)
    (cover : ∀ j b, m.blocks[j]? = some (some b) → q.owns j ∨ False) : reclaimed out := by
  intro j c live
  have prior := (Array.getElem?_eq_some_iff.mp live).choose
  rw [change.size] at prior
  by_cases plan : q.owns j
  · cases (change.freed _ plan).symm.trans live
  rw [change.same _ prior plan] at live
  exact (cover _ _ live).resolve_left plan

theorem Context.unwind (h : Context g q f x y) (link : Header.Linked Mini.library p)
    {c : Block} (simple : ScalarExit.SimpleAs c d.ptr) (answer : Int) :
    ∃ out, Segment p (.live (f.tail ending) [.num answer] (f.released d c g.tail.cost))
        (.live ending [.num answer] out)
        [.entered ⟨y.loc,0,trackedDtorName⟩,.entered ⟨x.loc,0,trackedDtorName⟩] ∧
      out.scopes = [{}] ∧ reclaimed out := by
  rw [h.cleanup]
  let m := f.returned d c g.tail.cost
  have order := h.order
  have room := h.room
  have first := Local.destroy (p := p) (f := f) (n := g.tail.cost) (k := teardown q x y)
    (vs := [.num answer]) (by omega) simple
  have size : m.blocks.size = f.extent + (g.tail.cost+3) := Object.holes_size _ _
  have rt : m.constantFloor = none := h.left.direct.runtime
  have keep : ∀ j, Kept f.data.before m j := fun _ lt => Object.holes_at lt _
  have plan := h.plan.transport (fun j _ => keep j) rt
  have one := h.left.transport (fun j _ => keep j) rt
  have two := h.right.transport (fun j _ => keep j) rt
  have cover : ∀ j c, m.blocks[j]? = some (some c) → q.owns j ∨ y.owns j ∨ x.owns j := by
    intro j slot live
    by_cases prior : j < f.extent
    · rw [keep _ prior] at live
      exact (h.cover _ _ live).imp_right Or.symm
    have pad := Changes.holes f.data.before (g.tail.cost+3) (fun _ => False)
    have gone : m.blocks[j]? = some none := pad.retired _ (Nat.le_of_not_lt prior)
      (Array.getElem?_eq_some_iff.mp live).choose
    cases gone.symm.trans live
  have apart1 : ∀ j, x.owns j → ¬q.owns j := by unfold Item.owns Plan.owns; omega
  have apart2 : ∀ j, y.owns j → ¬q.owns j := by unfold Item.owns Plan.owns; omega
  have diff : ∀ j, x.owns j → ¬y.owns j := by unfold Item.owns; omega
  let tail := Instr.destroy "" (.loc q.loc) :: .expire :: ending
  obtain ⟨u,runY,planU,scopeU,sizeU,tailU,deadY,otherY⟩ :=
    LocalTracked.destroy (k := .destroy trackedDtorName (.loc x.loc) :: tail) (vs := [.num answer])
      link two plan apart2 Budget.initial_legal (by omega)
  have coverU := remove sizeU tailU deadY otherY cover
  have oneU := one.transport
    (fun j own lt => otherY j lt (diff _ own) (apart1 _ own)) planU.layout.direct.runtime
  obtain ⟨v,runX,planV,scopeV,sizeV,tailV,deadX,otherX⟩ :=
    LocalTracked.destroy (k := tail) (vs := [.num answer]) link oneU planU apart1
      Budget.initial_legal.record (by omega)
  have coverV := remove (F := fun _ => False) sizeV tailV deadX otherX
    (fun j b live => (coverU j b live).imp_right Or.inl)
  obtain ⟨out,close,drop⟩ := planV.layout.destroy (p := p) (k := .expire :: ending)
    (vs := [.num answer])
  have empty := remaining drop coverV
  have scopes : out.scopes = [f.scheduled,{}] := by
    rw [drop.scopes,scopeV,scopeU]
    change (f.after d c).scopes = _
    rw [h.earlier.scopes,h.rest]
  have last : To p (.live (.expire :: ending) [.num answer] out)
      (.live ending [.num answer] out.leave) := Segment.one rfl rfl
  refine ⟨out.leave,first.trans (runY.trans (runX.trans (close.trans last))),?_⟩
  rw [EmptyScope.leave scopes empty]
  exact ⟨rfl,empty⟩

theorem Context.finish (h : Context g q f x y) (link : Header.Linked Mini.library p)
    (answer : Int) : Exit p f d g.tail.cost answer := by
  intro c simple
  obtain ⟨out,run,rest⟩ := h.unwind link simple answer
  exact ⟨out,_,run,rest⟩

theorem prepared (link : Header.Linked Mini.library p) (conditions : Conditions g l a b)
    (req : Request d g mid choice) : Prepared p d g (objectsOf (resource l)) (pre g l a b) a b := by
  obtain ⟨f,x,y,left,right,h,run⟩ := start link conditions
  exact ⟨f,x,y,left,right,h.pair req,run,h.finish link⟩

theorem verify {V : View Item} (entry : Caller.Entry p d g (objectsOf (resource l)) mid (pre g l a b))
    (req : Request d g mid choice) (link : Header.Linked Mini.library p)
    (conditions : Conditions g l a b) (spec : Spec p d V (objectsOf (resource l)))
    (setup : Setup p d V (objectsOf (resource l))) :
    VerifiedMain p (· = pick a b choice) (fun _ => False) :=
  Caller.verify entry req (prepared link conditions req) spec setup

end Theseus.Library.RefArray.Caller.Objects
