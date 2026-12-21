import Theseus.Framework.ProtocolSafety
import Theseus.Applications.CellCompat
import Theseus.Library.Concurrent.FifoClient

/-! Implementation-independent clients. The scalar uses its reference
    operation contract. For the queue the certified sequential segments
    give exact charges, including a one-slot failed pop. -/
noncomputable section
namespace ProtocolCheck
open Theseus Framework Library Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

namespace Scalar
open Applications.Protected

def rate (_ : Unit) : Nat := 0

theorem method {p : Program} {loc : Guard.Loc} {n : Int} (spec : Cell.Spec p) :
    Protocol.Priced p (Cell.source loc n).toInterface (Cell.model n) resources rate := by
  intro γ m x t op old eligible room
  have call := Applications.Protected.method (loc:=loc) (n:=n) spec γ m x t op old eligible room
  simp only [resources,Scoped.resources] at call ⊢
  iintro ⟨W,⟨%before,X⟩,-⟩
  imod call $$ [$W $X] with ⟨%v,%out,%facts,W,⟨%after,Y⟩,-⟩
  · ipureintro
    exact before
  imodintro
  iexists v,out
  iframe
  ipureintro
  exact ⟨⟨facts.1,facts.2.1,by rw [before.2,after.2];rfl⟩,after⟩

theorem client {p : Program} {loc : Guard.Loc} {n : Int}
    (entry : Cell.Entry p loc n) (ok : Fits n) (spec : Cell.Spec p) :
    Protocol.Plan p (Cell.source loc n) (Cell.model n) resources (post n) rate :=
  ⟨verify entry ok spec,method spec,fun _ _ => Nat.le_refl 0⟩
end Scalar

namespace QueueCheck
open FIFO

def rate : Op → Nat | .push _ => 2 | .pop => 1

theorem method {p : Program} {cfg : Setup.Config} {V : Queue.View}
    (spec : Queue.CertifiedSpec p V) :
    Protocol.Priced p (interface cfg) (model cfg.n) (resources cfg V) rate := by
  intro γ m xs t op old fit room
  change m.blocks.size + 2 ≤ 2^31 at room
  cases op with
  | push x =>
    simp only [push_step,resources,interface]
    iintro ⟨W,⟨%ctx,H⟩,L⟩
    have path := (spec.push cfg.site 0 cfg.n xs x fit).segment
      (i:=info cfg (.push x)) (order:=[0,1]) (stack:=[.num x,.ptr cfg.site.loc])
      (k:=[]) (vs:=[]) (γ:=γ) (R:=integer γ (cfg.out t) 0 old) (m:=m)
      rfl (fun _ _ => rfl) ctx.live room
    simp only [Queue.View.obj,Queue.unitR] at path
    imod path $$ [$W $H $L] with ⟨%out,%facts,W,H,-,L⟩
    obtain ⟨steps,live,change⟩ := facts
    ihave %slot := Indexed.agreement $$ [$W $L]
    obtain ⟨b,cell⟩ := slot
    imodintro
    iexists boolean (decide (xs.length < cfg.n)),out
    iframe
    ipureintro
    exact ⟨⟨steps,push_observe (cell.load (by intro h; cases h)) x _,change.size⟩,
      ctx.after change live⟩
  | pop =>
    simp only [pop_step,resources,interface]
    iintro ⟨W,⟨%ctx,H⟩,L⟩
    have path := (spec.pop cfg.site 0 cfg.n xs (cfg.out t) 0 old (ctx.outside t)).segment
      (i:=info cfg .pop) (order:=[0,1]) (stack:=[.loc (cfg.out t),.ptr cfg.site.loc])
      (k:=[]) (vs:=[]) (γ:=γ) (R:=iprop(emp)) (m:=m)
      rfl (fun _ _ => rfl) ctx.live (by omega)
    simp only [Queue.View.obj,Queue.output] at path
    imod path $$ [$W $H $L] with ⟨%out,%facts,W,H,L,-⟩
    obtain ⟨steps,live,change⟩ := facts
    ihave %slot := Indexed.agreement $$ [$W $L]
    obtain ⟨b,cell⟩ := slot
    imodintro
    iexists boolean (!xs.isEmpty),out
    iframe
    ipureintro
    exact ⟨⟨steps,pop_observe (cell.load (by intro h; cases h)) _,change.size⟩,
      ctx.after change live⟩

theorem client {p : Program} {cfg : Setup.Config} {ops : Bool → List Op} {V : Queue.View}
    (entry : Entry p cfg ops) (ok : Setup.Valid cfg)
    (eligible : ∀ t op, op ∈ ops t → valid op)
    (room : cfg.cost + 2 * remaining (source cfg ops).workers + 1 ≤ 2^31)
    (spec : Queue.CertifiedSpec p V) :
    Protocol.Plan p (source cfg ops) (model cfg.n) (resources cfg V) (Result cfg.n) rate :=
  ⟨verify entry ok eligible room spec,method spec,by intro op _; cases op <;> simp [rate,model]⟩
end QueueCheck

end ProtocolCheck
