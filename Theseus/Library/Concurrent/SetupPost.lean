import Theseus.Library.Concurrent.Setup

/-! Returning from main first destroys the later output scalar, then the
borrowed view. The remaining scalar and buffer expire at the block exit.
Keep the last live state available for the resource-closure argument. -/
noncomputable section
namespace Theseus.Library.Concurrent.Setup
open Logic Logic.Indexed Iris Iris.BI
open Theseus.Library.Queue
local bi (IProp CppGF)

variable {p : Program} {cfg : Config} {V : View} {m final : Memory} {γ : GName} {b : Block}
  {xs cells : List Int} {old old₀ old₁ answer : Int}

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

/-! After joining, call the actual size observer, unwind main and close
the borrowed representation. The stronger path theorem witnesses the
empty live store one step before returning the integer result. -/
/-- The last live control state has finished all local cleanup. -/
def last : Code := [.jump .ret,.endCall "main" .int]

theorem retireOther (ctx : Ctx cfg V m) :
    heap γ m ∗ owner γ (cfg.out true).block .auto .int 1 ∗ integer γ (cfg.out true) 0 old₁ ⊢
      |==> (heap γ (Client.remove m 11) ∗ ⌜∃ b, m.blocks[11]? = some (some b)⌝) := by
  change heap γ m ∗ owner γ 11 .auto .int 1 ∗ integer γ ⟨11,0⟩ 0 old₁ ⊢ _
  iintro ⟨W,O,Y⟩
  ihave %owned := owner_agreement $$ [$W $O]
  obtain ⟨b,alloc⟩ := owned
  have retire := retire_array (γ:=γ) (xs:=[old₁]) (g:=0) alloc
    (Client.remove.dead alloc.present) Client.remove.other ctx.runtime
  have one : integer γ ⟨11,0⟩ 0 old₁ ⊢ slice γ ⟨11,0⟩ 0 [old₁] := by
    simp only [slice]
    iintro X
    iframe
  ihave X := one $$ Y
  imod retire $$ [$W $O $X] with W
  imodintro
  iframe
  ipureintro
  exact ⟨b,alloc.present⟩

theorem finish (spec : CertifiedSpec p V) (ctx : Ctx cfg V m) :
    heap γ m ∗ V.own cfg.site 0 cfg.n γ xs ∗
      integer γ (cfg.out false) 0 old₀ ∗ integer γ (cfg.out true) 0 old₁ ∗ Frame cfg γ ⊢
    |==> (∃ final : Memory, ⌜To p (.live Client.returning [.num answer] m)
      (.live last [.num answer] final) ∧ Clean final⌝ ∗ heap γ final) := by
  have remove := retireOther (γ:=γ) (old₁:=old₁) ctx
  have destroy := (spec.destroy cfg.site γ 0 cfg.n xs (Client.remove m 11)
    Client.expiry [.num answer] ctx.remove).segment (F:=iprop(emp))
  unfold Frame
  iintro ⟨W,Q,X,Y,A,O,P⟩
  imod remove $$ [$W $P $Y] with ⟨W,%owned⟩
  obtain ⟨b,present⟩ := owned
  imod destroy $$ [$W $Q] with ⟨%e,%out,%ev,%path,W,⟨%cells,%facts,R⟩,-⟩
  obtain ⟨rfl,rfl,gone,len,_⟩ := facts
  simp only [resume] at path
  have releaseAll := release (γ:=γ) (old:=old₀) ctx present gone len
  imod releaseAll $$ [$W $R $A $O $X] with ⟨W,%clean⟩
  imodintro
  iexists out.leave
  iframe
  ipureintro
  have endScope : To p (.live Client.expiry [.num answer] out)
      (.live last [.num answer] out.leave) := Segment.one rfl rfl
  exact ⟨(ctx.leave present).trans (path.trans endScope),clean⟩

def Config.info (cfg : Config) : Info := ⟨.int,.prvalue,cfg.d.loc cfg.row 10⟩

theorem enterSize (ctx : Ctx cfg V m) :
    To p (.live cfg.finish [] m)
      (.live (.invoke cfg.info sizeName [0] :: Client.returning) [.ptr cfg.site.loc] m) := by
  have path : To p (.live cfg.finish [] m)
      (.live (.eval (cfg.d.result (.size cfg.row)) :: Client.returning) [] m) :=
    Segment.one rfl rfl
  have receiver := Client.evalReceiver (p:=p) (observer:=true) (pos:=cfg.d.loc cfg.row 10)
    ctx.live ctx.receiver
  exact path.trans (Arguments.call1.trans (receiver _ _))

theorem cleanup (spec : CertifiedSpec p V) (ctx : Ctx cfg V m) (room : m.blocks.size + 1 ≤ 2^31) :
    heap γ m ∗ V.own cfg.site 0 cfg.n γ xs ∗
      integer γ (cfg.out false) 0 old₀ ∗ integer γ (cfg.out true) 0 old₁ ∗ Frame cfg γ ⊢
    |==> (∃ final : Memory, ⌜To p (.live cfg.finish [] m)
      (.live last [.num xs.length] final) ∧ Clean final⌝ ∗ heap γ final) := by
  have observe := (spec.size cfg.site 0 cfg.n xs γ cfg.info Client.returning [] m [0]
    [.ptr cfg.site.loc] rfl (fun _ _ => rfl) ctx.live room).segment (F:=iprop(emp))
  simp only [Indexed.View.result,View.obj,unitR] at observe
  iintro ⟨W,Q,X,Y,F⟩
  imod observe $$ [$W $Q] with ⟨%e,%out,%ev,%path,W,⟨%facts,Q,-⟩,-⟩
  obtain ⟨rfl,rfl,live,step⟩ := facts
  simp only [resume] at path
  have done := finish (γ:=γ) (xs:=xs) (old₀:=old₀) (old₁:=old₁) (answer:=xs.length)
    spec (ctx.after step live)
  imod done $$ [$W $Q $X $Y $F] with ⟨%final,%facts,W⟩
  imodintro
  iexists final
  iframe
  ipureintro
  exact ⟨(enterSize ctx).trans (path.trans facts.1),facts.2⟩

theorem post (spec : CertifiedSpec p V) (ctx : Ctx cfg V m) (room : m.blocks.size + 1 ≤ 2^31) :
    heap γ m ∗ V.own cfg.site 0 cfg.n γ xs ∗
      integer γ (cfg.out false) 0 old₀ ∗ integer γ (cfg.out true) 0 old₁ ∗ Frame cfg γ ⊢
    wp p (.live cfg.finish [] m) [] (results (· = xs.length) (fun _ => False)) := by
  refine BIBase.Entails.trans ?_ wp_update
  have cleaned := cleanup (γ:=γ) (xs:=xs) (old₀:=old₀) (old₁:=old₁) spec ctx room
  iintro H
  imod cleaned $$ H with ⟨%final,%facts,W⟩
  obtain ⟨path,_,scopes⟩ := facts
  have none : final.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  have exit := path.trans (Arguments.mainReturn none)
  imodintro
  iapply exit.wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  rfl

end Theseus.Library.Concurrent.Setup
