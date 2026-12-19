import Theseus.Library.Concurrent.Recovery
import Theseus.Library.Concurrent.FifoClient
import Theseus.Logic.Guard

/-! Factor every terminating main through an empty live store, before
the final return discards memory. Both join and cleanup use the actual
sequential suffix of this program. -/
noncomputable section
namespace Theseus.Library.Concurrent.FIFO
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {cfg : Setup.Config} {ops : Bool → List Op} {V : Queue.View}
    {h : Log Op Answer} {es : List Race.Event} {u : State} {o : Outcome}

def Released (p : Program) (cfg : Setup.Config) (ops : Bool → List Op)
    (h : Log Op Answer) (es : List Race.Event) (u : State) :=
  ∃ m final xs,
    Path p (source cfg ops) (.boot (initial p)) (.finish h es ((source cfg ops).finish m)) ∧
    Reaches p .all ((source cfg ops).finish m) u ∧ Result cfg.n h xs ∧
    To p ((source cfg ops).finish m) (.live Setup.last [.num xs] final) ∧ Setup.Clean final

theorem release (spec : Queue.CertifiedSpec p V)
    (good : Verified p (source cfg ops) (model cfg.n) (resources cfg V) (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) (.finish h es u)) :
    Released p cfg ops h es u := by
  apply pure_soundness (PROP := Assertion)
  refine (show iprop(⊢ |==> ⌜Released p cfg ops h es u⌝) from ?_).trans bupd_elim
  have recovered := good.recover path
  simp only [Returned,Resources.both,resources] at recovered
  imod recovered with ⟨%γ,%m,%ws,%xs,%facts,W,⟨%ctx,H⟩,X,Y,F⟩
  obtain ⟨started,run,tr,_,room⟩ := facts
  have cleaned := Setup.cleanup (γ:=γ) (xs:=xs)
    (old₀:=(ws false).last) (old₁:=(ws true).last) spec ctx room
  imod cleaned $$ [$W $H $X $Y $F] with ⟨%final,%data,-⟩
  imodintro
  ipureintro
  exact ⟨m,final,xs.length,started,run,result tr,data⟩

theorem teardown (spec : Queue.CertifiedSpec p V)
    (good : Verified p (source cfg ops) (model cfg.n) (resources cfg V) (Result cfg.n))
    (path : Path p (source cfg ops) (.boot (initial p)) (.finish h es (.final o))) :
    ∃ m z, Setup.Clean m ∧ Result cfg.n h z ∧ o = .normal z ∧
      Path p (source cfg ops) (.boot (initial p))
        (.finish h es (.live Setup.last [.num z] m)) ∧
      Reaches p .all (.live Setup.last [.num z] m) (.final o) := by
  obtain ⟨_,final,z,start,run,answer,segment,clean⟩ := release spec good path
  obtain ⟨_,walk⟩ := Logic.observed run
  obtain ⟨part,_,_,tail⟩ := segment.factor walk
  have none : final.actions = [] := by
    simp [Memory.actions,clean.2,Memory.interleaveExits]
  have exit := Arguments.mainReturn (n:=z) (p:=p) none
  obtain ⟨_,_,_,rest⟩ := exit.factor tail
  refine ⟨final,z,clean,answer,?_,start.tail part.reaches,tail.reaches⟩
  cases rest with
  | refl => rfl
  | cons step => cases step

end Theseus.Library.Concurrent.FIFO
