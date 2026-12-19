import Theseus.Library.DirectDestroy
import Theseus.Library.TwoFields
import Theseus.Library.Mini.TrackedCount

/-! The library's scalar delete re-enters the imported Tracked destructor.
After the event, both members end and all three blocks are retired. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q : Plan} {b : Budget} {x : Item}
  {k : Code} {vs : Stack} {i : Info} {e : Expr}

def during (m : Memory) (x : Item) (hdr : Block := x.header .live) :=
  Method.Direct.during m x.loc hdr
def done (m : Memory) (q : Plan) (b : Budget) (x : Item) (hdr : Block := x.header .live) :=
  Method.padded (counted (during m x hdr) q b) 1

theorem active (h : ItemAt m q x) : ItemAt (during m x) q x .destroying := by
  have v := h.payload.transport (out := during m x)
    (by simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.payload]) h.payload.runtime
  have l := h.plan.transport (out := during m x)
    (by simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.plan]) h.plan.runtime
  exact ⟨⟨h.layout.direct.destroying,⟨_,v.present⟩,⟨_,l.present⟩⟩,v,l⟩

theorem keep (outside : ¬x.owns j) (hdr : Block := x.header .live) : (during m x hdr).blocks[j]? = m.blocks[j]? := by
  have ne : x.root ≠ j := by rintro rfl; exact outside (by simp [Item.owns])
  simp [during,Method.Direct.during,OneField.replace,Item.loc,ne]

theorem during_plan (plan : PlanAt m q b) (apart : ∀ j, x.owns j → ¬q.owns j)
    (hdr : Block := x.header .live) :
    PlanAt (during m x hdr) q b :=
  plan.transport (fun j own _ => keep (fun h => apart j h own) hdr) plan.destroyed.runtime

theorem counted_plan (plan : PlanAt m q b) (apart : ∀ j, x.owns j → ¬q.owns j)
    (hdr : Block := x.header .live) :
    PlanAt (done m q b x hdr) q b.record ∧ Changes (during m x hdr) (done m q b x hdr) 1 q.owns := by
  obtain ⟨post,change⟩ := record (during_plan plan apart hdr)
  exact ⟨post.padded,change.trans (Changes.holes _ 1 _)⟩

theorem destroy_record {hdr : Block} (link : Header.Linked library p) (h : Members m q x)
    (d : Method.Direct m x.loc hdr trackedCls) (live : hdr.phase = .live) (ok : hdr.owedAt = none)
    (shape : TwoFields.Shape hdr x.root "d5" "d6" 0 8) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31) :
    Segment p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m)
      (.live k vs (TwoFields.erase (done m q b x hdr) x.root)) [.entered ⟨x.loc,hdr.generation,trackedDtorName⟩] := by
  have start := d.destroy (name := trackedDtorName) (code := Source.trackedDtor.body)
    (k := k) (vs := vs) rfl live ok rfl (Source.trackedDtor_def link) room
  have a : Members (during m x hdr) q x := by
    refine ⟨⟨_,d.destroying,shape.fields⟩,h.payload.transport ?_ d.runtime,
      h.plan.transport ?_ d.runtime⟩
    all_goals simp [during,Method.Direct.during,OneField.replace,Item.loc,Item.payload,Item.plan]
  have run := body (p := p) a (during_plan plan apart hdr) legal
  obtain ⟨after,changes⟩ := counted_plan plan apart hdr
  have endItem : Members (done m q b x hdr) q x :=
    a.transport (fun j mem lt => changes.same _ lt (apart j mem)) after.destroyed.runtime
  have endRoot := d.destroying.transport (out := done m q b x hdr)
    (changes.same _ (Array.getElem?_eq_some_iff.mp d.destroying.present).choose
      (apart _ (by simp [Item.owns,Item.loc]))) after.destroyed.runtime
  refine start.trans (w := []) ((run _ _).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: Method.Direct.cleanup x.loc k) (.unit :: vs)
    (Method.frame trackedCls x.loc .none (counted (during m x hdr) q b))) rfl rfl ?_
  refine Method.leave.trans ?_
  refine To.step (u := .live (Method.Direct.cleanup x.loc k) (.unit :: vs) (done m q b x hdr)) rfl rfl ?_
  refine To.step (u := .live (.destroyMembers (.loc x.loc) :: .barrier :: k) vs (done m q b x hdr))
    rfl rfl ?_
  have finalShape : TwoFields.Shape {hdr with phase := .destroying} x.root "d5" "d6" 0 8 :=
    ⟨shape.complete,shape.whole,shape.elems,shape.pending,shape.fields⟩
  exact (TwoFields.teardown finalShape endRoot.present endItem.payload.present
    endItem.plan.present rfl rfl).trans (Segment.one rfl rfl)

theorem destroy (link : Header.Linked library p) (h : ItemAt m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31) :
    Segment p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m)
      (.live k vs (TwoFields.erase (done m q b x) x.root)) [.entered ⟨x.loc,0,trackedDtorName⟩] := by
  exact destroy_record link (Members.dynamic h) h.layout.direct rfl rfl
    ⟨by simp [Item.header],rfl,rfl,rfl,rfl⟩ plan apart legal room

theorem disposal (h : Members m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (hdr : Block) :
    let out := TwoFields.erase (done m q b x hdr) x.root
    PlanAt out q b.record ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
    out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?) := by
  dsimp only
  let mid := done m q b x hdr
  have size : (during m x hdr).blocks.size = m.blocks.size := by
    simp [during,Method.Direct.during,OneField.replace]
  have bound : x.root+2 < m.blocks.size := (Array.getElem?_eq_some_iff.mp h.plan.present).choose
  obtain ⟨after,change⟩ := counted_plan plan apart hdr
  have post : mid.blocks.size = m.blocks.size+1 := change.size.trans (by rw [size])
  refine ⟨?_,change.scopes,TwoFields.size.trans post,?_,?_,?_⟩
  · exact after.transport (fun j own _ => TwoFields.other (fun mem => apart j mem own))
      after.destroyed.runtime
  · rw [TwoFields.other (by unfold TwoFields.owns; omega)]
    exact change.retired _ (by omega) (by change _ < mid.blocks.size; omega)
  · exact fun _ mem => TwoFields.dead (by change _ < mid.blocks.size; omega) mem
  · intro j lt notItem notPlan
    exact (TwoFields.other notItem).trans ((change.same j (by omega) notPlan).trans (keep notItem hdr))

theorem delete (link : Header.Linked library p) (h : ItemAt m q x) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31)
    (arg : Eval p e m (.ptr x.loc) m) :
    ∃ out, Segment p (.live (.eval (.deleteObj i false e) :: k) vs m)
        (.live k (.unit :: vs) out) [.entered ⟨x.loc,0,trackedDtorName⟩] ∧
      PlanAt out q b.record ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
      out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
      (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?) := by
  refine ⟨_,?_,disposal (Members.dynamic h) plan apart (x.header .live)⟩
  have free := h.layout.direct.delete (p := p) (i := i) (name := trackedDtorName)
    (k := k) (vs := vs) rfl rfl rfl
  exact (Segment.one (w := []) (t := .live (.eval e :: .free i false :: k) vs m) rfl rfl).trans
    ((arg _ _).trans (free.trans (destroy link h plan apart legal room)))

end Theseus.Library.Mini.Tracked
