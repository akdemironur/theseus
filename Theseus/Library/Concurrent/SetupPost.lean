import Theseus.Library.Concurrent.SetupLeave

/-! After joining, call the actual size observer, unwind main and close
the borrowed representation. The stronger path theorem witnesses the
empty live store one step before returning the integer result. -/
noncomputable section
namespace Theseus.Library.Concurrent.Setup
open Logic Logic.Indexed Iris Iris.BI
open Theseus.Library.Queue
local bi (IProp CppGF)

variable {p : Program} {cfg : Config} {V : View} {m : Memory} {γ : GName}
  {xs : List Int} {old₀ old₁ answer : Int}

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
