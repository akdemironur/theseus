import Theseus.Library.Concurrent.FifoMethod
import Theseus.Library.Concurrent.SetupPre
import Theseus.Library.Concurrent.SetupPost
import Theseus.Library.Concurrent.FifoHistory

/-! Set up the caller's two output cells, transfer ownership at the
start of the pool and use the returned resources after both joins. -/
noncomputable section
namespace Theseus.Library.Concurrent.FIFO
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {cfg : Setup.Config} {V : Queue.View}
    {ops : Bool → List Op} {γ : GName} {ws : Workers Op Answer}
    {h : Log Op Answer} {xs : List Int} {m : Memory}

theorem init (spec : Queue.CertifiedSpec p V) (ok : Setup.Valid cfg)
    (room : cfg.cost + 2 * remaining (source cfg ops).workers + 1 ≤ 2^31) :
    world γ {} ⊢ |==> (∃ m,
      ⌜To p (source cfg ops).setup (.live [] [] m) ∧
        (model cfg.n).room (remaining (source cfg ops).workers) m⌝ ∗
      (resources cfg V).both γ (model cfg.n).start (source cfg ops).workers m) := by
  have prepared := Setup.pre spec ok [] γ
  simp only [List.append_nil] at prepared
  simp only [Resources.both,resources,model,Source.workers,source]
  iintro W
  imod prepared $$ W with ⟨%out,%facts,W,H,X,Y,F⟩
  obtain ⟨run,ctx,size⟩ := facts
  imodintro
  iexists out
  iframe
  ipureintro
  exact ⟨⟨run,by unfold Model.room; rw [size]; exact room⟩,ctx⟩

theorem returnRule (spec : Queue.CertifiedSpec p V)
    (tr : Trace (source cfg ops) (model cfg.n) ws h xs)
    (room : m.blocks.size + 1 ≤ 2^31) :
    (resources cfg V).both γ xs ws m ⊢
    wp p ((source cfg ops).finish m) [] (results (Result cfg.n h) (fun _ => False)) := by
  change _ ⊢ wp p (.live cfg.finish [] m) [] (results (Result cfg.n h) (fun _ => False))
  refine BIBase.Entails.trans ?_ wp_update
  simp only [Resources.both,resources]
  iintro ⟨W,⟨%ctx,H⟩,X,Y,F⟩
  have cleaned := Setup.cleanup (γ:=γ) (xs:=xs)
    (old₀:=(ws false).last) (old₁:=(ws true).last) spec ctx room
  imod cleaned $$ [$W $H $X $Y $F] with ⟨%final,%facts,W⟩
  obtain ⟨path,_,scopes⟩ := facts
  have none : final.actions = [] := by
    simp [Memory.actions,scopes,Memory.interleaveExits]
  have exit := path.trans (Arguments.mainReturn none)
  imodintro
  iapply exit.wp (wp_end ?_) $$ W
  iintro _
  unfold results
  ipureintro
  exact result tr

end Theseus.Library.Concurrent.FIFO
