import Theseus.Library.Mini.ClientNoGrowth
import Theseus.Library.ScalarExit
import Theseus.Library.EmptyScope
import Theseus.Logic.ArrayOwnership

/-! At scope exit the pointer local is interleaved before the scheduled
destructors. Releasing it needs its own tickets, but no access to the
old element which was invalidated by successful growth. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m out : Memory}
  {ptr : Saved} {p : Program} {γ : GName} {k : Code} {vs : Stack} {w : Word} {Φ : Post}
  {x : Item} {s : Site} {b : Budget} {R : Assertion} {id : String} {n : Nat}

def scheduled (d : Owners) (r : Plan) : Code :=
  [.destroy trackedDtorName (.loc d.second.loc),.destroy trackedDtorName (.loc d.first.loc),
    .destroy dtorName (.loc d.site.loc),.destroy "" (.loc r.loc),.expire]

private theorem sameRoot (j : Nat) : (Value.loc ⟨j,0⟩ == Value.loc ⟨j,0⟩) = true := by
  change (j == j && true) = true; simp

theorem Frame.cleanup (spec : Spec p c) (h : Frame c g d (some ptr) q m) :
    cleanupCode m = .destroy "" (.loc ptr.loc) :: scheduled d q.plan := by
  obtain ⟨a,ha,la⟩ := spec.locals.planActive h.plan
  obtain ⟨b,hb,lb⟩ := spec.locals.vectorActive h.valid
  obtain ⟨u,hu,lu⟩ := c.lv.active h.first
  obtain ⟨v,hv,lv⟩ := c.lv.active h.second
  obtain ⟨late,_,here⟩ := h.saved ptr rfl
  have notSecond : (Value.loc d.second.loc == Value.loc ptr.loc) = false := by
    change (d.second.root == ptr.index && true) = false
    simp [show d.second.root ≠ ptr.index by omega]
  unfold Item.loc Saved.loc at notSecond
  simp only [cleanupCode,Memory.actions,h.scopes,Owners.named,binding,Owners.scope,
    Item.loc,Saved.loc,Site.loc,Plan.loc,scheduled]
  simp [ha,hb,hu,hv,here,la,lb,lu,lv,Saved.block,Memory.interleaveExits,
    show (Phase.live != Phase.ended) = true by rfl,notSecond,sameRoot]

def Remaining (m : Memory) (W : Nat → Prop) :=
  ∀ j blk, m.blocks[j]? = some (some blk) → W j

theorem Frame.dropSaved (h : Frame c g d (some ptr) q m) :
    let u := Dynamic.released m ptr.index
    c.v.live d.site q u ∧ c.pv.live q.plan u ∧
    c.lv.live u q.plan d.first g.lhs ∧ c.lv.live u q.plan d.second g.rhs ∧
    Remaining u (fun j => q.touches d.site j ∨ d.second.owns j ∨ d.first.owns j) := by
  let u := Dynamic.released m ptr.index
  obtain ⟨late,_,here⟩ := h.saved ptr rfl
  have order := h.order
  have rt := c.v.runtime h.valid
  have keep : ∀ j, q.touches d.site j → u.blocks[j]? = m.blocks[j]? := by
    intro j owns
    apply Dynamic.released_other
    rintro rfl; exact h.pointer_safe (x := ptr) rfl owns
  refine ⟨c.v.extend h.valid (fun j _ => keep j) rt,
    c.pv.extend h.plan (fun j _ plan => keep j (.inr plan)) rt,?_,?_,?_⟩
  · exact c.lv.extend h.first (fun _ _ own => Dynamic.released_other m
      (by unfold Item.owns at own; omega)) rt
  · exact c.lv.extend h.second (fun _ _ own => Dynamic.released_other m
      (by unfold Item.owns at own; omega)) rt
  · intro j blk live
    by_cases stale : j = ptr.index
    · subst j; cases (Dynamic.released_at here).symm.trans live
    rw [Dynamic.released_other _ stale] at live
    rcases h.cover j blk live with v|l|r|⟨z,mem,eq⟩
    · exact .inl v
    · exact .inr (.inr l)
    · exact .inr (.inl r)
    · exact (stale (eq.trans (congrArg Saved.index (Option.mem_some_iff.mp mem).symm))).elim

theorem Frame.releaseSaved (spec : Spec p c) (h : Frame c g d (some ptr) q m)
    (next : heap γ (Dynamic.released m ptr.index) ∗ R ⊢
      wp p (.live (scheduled d q.plan ++ k) vs (Dynamic.released m ptr.index)) w Φ) :
    heap γ m ∗ ptr.rights γ ∗ R ⊢ wp p (.live (.leave :: k) vs m) w Φ := by
  obtain ⟨late,_,here⟩ := h.saved ptr rfl
  have nz : ptr.index ≠ 0 := by omega
  have plain : ScalarExit.SimpleAs (ptr.block g.keep) ptrTy :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  refine To.wp (t := .live (cleanupCode m ++ k) vs m) (Segment.one rfl rfl) ?_
  rw [h.cleanup spec]
  apply (ScalarExit.destroy_typed (t := ptrTy) rfl plain nz here).wp
  refine BIBase.Entails.trans ?_ wp_update
  have retire := retire_region (γ := γ) (kind := .auto) (t := ptrTy) (g := 0)
    (vs := [.ptr ptr.pointer]) ⟨nz,here,rfl,rfl,rfl⟩ (Dynamic.released_at here)
    (fun _ ne => Dynamic.released_other m ne) (show m.constantFloor = none from c.v.runtime h.valid)
  simp only [List.length_singleton,region] at retire
  unfold Saved.rights Saved.loc
  iintro ⟨W,⟨O,X⟩,F⟩
  imod retire $$ [$W $O $X] with W
  imodintro
  iapply next $$ [$W $F]

end Theseus.Library.Mini.Caller
