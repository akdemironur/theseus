import Theseus.Logic.CertifiedMethod
import Theseus.Library.Concurrent.FifoArguments

/-! Only the caller's output cell is available with the protected FIFO.
The return value and output are read from the actual method result, even
when the queue is full or empty. -/
noncomputable section
namespace Theseus.Library.Concurrent.FIFO
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def resources (cfg : Setup.Config) (V : Queue.View) : Resources (List Int) where
  shared γ xs m := iprop(⌜Setup.Ctx cfg V m⌝ ∗ V.own cfg.site 0 cfg.n γ xs)
  localOwn γ t z := integer γ (cfg.out t) 0 z
  frame := Setup.Frame cfg

variable {p : Program} {cfg : Setup.Config} {V : Queue.View}
    {t : Bool} {m : Memory} {z : Int}

theorem push_step (xs : List Int) (old x : Int) :
    (model cfg.n).apply t (.push x) old xs =
      ((.pushed (decide (xs.length < cfg.n)),old),Queue.pushes cfg.n xs x) := by
  by_cases h : xs.length < cfg.n <;> simp [model,request,Fifo.step,h,Queue.pushes,output]

theorem pop_step (xs : List Int) (old : Int) :
    (model cfg.n).apply t .pop old xs =
      ((.popped (!xs.isEmpty) (Queue.popped xs old),Queue.popped xs old),xs.tail) := by
  cases xs <;> rfl

theorem push_observe (read : m.load (.loc (cfg.out t)) = .ok (.num z)) (x : Int) (b : Bool) :
    observe cfg t (.push x) (boolean b) m = some (.pushed b,z) := by
  cases b <;> simp [observe,boolean,read,guard]

theorem pop_observe (read : m.load (.loc (cfg.out t)) = .ok (.num z)) (b : Bool) :
    observe cfg t .pop (boolean b) m = some (.popped b z,z) := by
  cases b <;> simp [observe,boolean,read,guard]

theorem method (spec : Queue.CertifiedSpec p V) :
    Implements p (interface cfg) (model cfg.n) (resources cfg V) := by
  intro γ m xs t op old fit room
  change m.blocks.size + 2 ≤ 2^31 at room
  cases op with
  | push x =>
    simp only [push_step,resources,interface]
    iintro ⟨W,⟨%ctx,H⟩,L⟩
    have path := (spec.push cfg.site 0 cfg.n xs x fit).segment
      (i := info cfg (.push x)) (order := [0,1]) (stack := [.num x,.ptr cfg.site.loc])
      (k := []) (vs := []) (γ := γ) (R := integer γ (cfg.out t) 0 old) (m := m)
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
    exact ⟨⟨steps,push_observe (cell.load (by intro h; cases h)) x _,Nat.le_of_eq change.size⟩,
      ctx.after change live⟩
  | pop =>
    simp only [pop_step,resources,interface]
    iintro ⟨W,⟨%ctx,H⟩,L⟩
    have path := (spec.pop cfg.site 0 cfg.n xs (cfg.out t) 0 old (ctx.outside t)).segment
      (i := info cfg .pop) (order := [0,1]) (stack := [.loc (cfg.out t),.ptr cfg.site.loc])
      (k := []) (vs := []) (γ := γ) (R := iprop(emp)) (m := m)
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
    refine ⟨⟨steps,pop_observe (cell.load (by intro h; cases h)) _,?_⟩,ctx.after change live⟩
    change out.blocks.size ≤ m.blocks.size + 2
    rw [change.size]
    omega

end Theseus.Library.Concurrent.FIFO
