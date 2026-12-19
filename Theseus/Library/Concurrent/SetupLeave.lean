import Theseus.Library.Concurrent.Setup

/-! Returning from main first destroys the later output scalar, then the
borrowed view. The remaining scalar and buffer expire at the block exit.
Keep the last live state available for the resource-closure argument. -/
noncomputable section
namespace Theseus.Library.Concurrent.Setup
open Logic Logic.Indexed Iris Iris.BI
open Theseus.Library.Queue
local bi (IProp CppGF)

variable {p : Program} {cfg : Config} {V : View} {m final : Memory} {γ : GName}
  {b : Block} {xs cells : List Int} {old answer : Int}

theorem Ctx.simple (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b)) :
    Client.Simple b :=
  ((ctx.covers _ _ present).resolve_left (by simp [Config.site,Site.ownsBlock])).2

theorem Ctx.actions (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b)) :
    m.actions = [("",.loc ⟨11,0⟩),("",.loc cfg.site.loc)] := by
  obtain ⟨q,hq,phase⟩ := V.active ctx.live
  have active := (ctx.simple present).2.2.1
  change m.blocks[3]? = some (some q) at hq
  have same : (Value.loc ⟨3,0⟩ == Value.loc ⟨3,0⟩) = true := by decide
  have diff : (Value.loc ⟨3,0⟩ == Value.loc ⟨11,0⟩) = false := by decide
  simp [Memory.actions,ctx.scopes,Config.scope,Config.site,Site.loc,hq,phase,present,active,
    List.filter_cons,show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,
    diff,same]

theorem Ctx.remove (ctx : Ctx cfg V m) :
    V.live cfg.site cfg.n (Client.remove m 11) := by
  refine V.preserve ctx.live ?_ ctx.runtime
  intro i inside
  apply Client.remove.other
  rintro rfl
  simp [Config.site,Site.ownsBlock] at inside

theorem Ctx.leave (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b)) :
    To p (.live Client.returning [.num answer] m)
      (.live (Client.destroyQueue cfg.site) [.num answer] (Client.remove m 11)) := by
  have unwind : To p (.live Client.returning [.num answer] m)
      (.live (.destroy "" (.loc ⟨11,0⟩) :: Client.destroyQueue cfg.site) [.num answer] m) := by
    refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num answer] m)
      rfl rfl (Segment.one ?_ rfl)
    change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num answer] m] = _
    rw [cleanupCode,ctx.actions present]
    rfl
  exact unwind.trans (Client.destroyScalar (ctx.simple present) (by decide) present)

def survivors (m : Memory) : Memory := ⟨m.blocks,[{owned := [2,1]},{}]⟩

theorem Ctx.cleared (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b))
    (gone : Destroyed cfg.site (Client.remove m 11) final) :
    Reverse.Client.Footprint (survivors final) [2,1] := by
  refine ⟨⟨[],rfl⟩,?_⟩
  intro i c hc
  change final.blocks[i]? = some (some c) at hc
  have outside : ¬cfg.site.ownsBlock i := by
    intro inside
    simp [gone.retired _ inside] at hc
  rw [gone.same _ outside] at hc
  have ne : i ≠ 11 := by
    intro eq
    simp [eq,Client.remove.dead present] at hc
  rw [Client.remove.other _ ne] at hc
  obtain ⟨which,simple⟩ := (ctx.covers _ _ hc).resolve_left outside
  exact ⟨by simp; omega,simple.1⟩

theorem Ctx.reduced (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b))
    (gone : Destroyed cfg.site (Client.remove m 11) final) :
    final.leave = (survivors final).leave := by
  have dead : final.blocks[11]? = some none := by
    rw [gone.same 11 (by simp [Config.site,Site.ownsBlock]),Client.remove.dead present]
  have root : final.blocks[3]? = some none :=
    gone.retired 3 (by simp [Config.site,Site.ownsBlock])
  have expired : ∀ (i : Nat), final.blocks[i]? = some none →
      Memory.retire final.blocks.size final.blocks i = final.blocks := by
    intro i retired
    cases final.blocks.size <;> simp [Memory.retire,retired]
  have listing : final.scopes = [cfg.scope,{}] := gone.scopes.trans ctx.scopes
  simp [Memory.leave,listing,Config.scope,dead,root,Memory.expire,
    expired _ dead,expired _ root,survivors]

def Clean (m : Memory) := Reverse.Client.Empty m ∧ m.scopes = [{}]

theorem release (ctx : Ctx cfg V m) (present : m.blocks[11]? = some (some b))
    (gone : Destroyed cfg.site (Client.remove m 11) final) (size : cells.length = cfg.n) :
    heap γ final ∗ slice γ cfg.site.base 0 cells ∗ owner γ cfg.site.base.block .auto .int cfg.n ∗
      owner γ (cfg.out false).block .auto .int 1 ∗ integer γ (cfg.out false) 0 old ⊢
      |==> (heap γ final.leave ∗ ⌜Clean final.leave⌝) := by
  have sweep := Reverse.Client.cleanup (γ:=γ) (objects:=[(2,[old]),(1,cells)])
    (m:=survivors final) (ctx.cleared present gone)
  have same : heap γ final ⊢ heap γ (survivors final) :=
    heap.transport (fun _ _ h => h) rfl
  rw [ctx.reduced present gone]
  refine BIBase.Entails.trans ?_ sweep
  rw [← size]
  simp only [Config.site,Config.out,Bool.false_eq_true,↓reduceIte,Reverse.Client.issued,
    List.length_cons,List.length_nil,slice]
  iintro ⟨W,X,A,O,Y⟩
  ihave W := same $$ W
  iframe

end Theseus.Library.Concurrent.Setup
