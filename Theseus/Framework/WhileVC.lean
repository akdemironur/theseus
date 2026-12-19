import Theseus.Framework.CostedWhile
import Theseus.Framework.Store

/-! Checked annotations for loops with memory-changing guards. The
transition abstracts one continuing iteration. Both the guard and the
body still have to run in the actual program under all allowed choices.
The remaining slot cost and the termination argument are independent. -/
namespace Theseus.Framework.VC
open Logic Logic.Indexed

/-- Free functions use a compound directly. A method may carry the
translator's single outer sequence. Intermediate statements stay visible. -/
structure LoopSite {p : Program} (d : Definition p) where
  index : Nat
  statements : List Stmt
  statement : Stmt
  body : d.fn.body = .block statements ∨ d.fn.body = .seq [.block statements]
  found : statements[index]? = some statement

def LoopSite.ofPosition {p : Program} {d : Definition p} (pos : Position d) : LoopSite d :=
  ⟨pos.index,pos.statements,pos.statement,.inl pos.body,pos.found⟩

def loopSite {p : Program} (d : Definition p) (index : Nat) : Except (List String) (LoopSite d) :=
  let pick (ss : List Stmt) (body : d.fn.body = .block ss ∨ d.fn.body = .seq [.block ss]) :=
    match eq : ss[index]? with
    | some s => Except.ok (LoopSite.mk (d := d) index ss s body eq)
    | none => Except.error ["statement index out of range",d.key,toString index]
  match shape : d.fn.body with
  | .block ss => pick ss (.inl shape)
  | .seq [.block ss] => pick ss (.inr shape)
  | _ => .error ["expected a compound statement in",d.key]

def LoopSite.link {h p : Program} {d : Definition h} (site : LoopSite d)
    (l : Header.Linked h p) : LoopSite (d.link l) :=
  ⟨site.index,site.statements,site.statement,site.body,site.found⟩

structure Plan (α β : Type) where
  valid : α → Memory → Prop
  footprint : α → Memory → Prop
  rank : α → Nat
  slots : α → Nat
  value : α → β
  tested : α → Memory → Bool → Memory → Prop
  move : α → Memory → Memory → α → Memory → Prop

variable {α β : Type} {p : Program} {test : Expr} {step : Stmt}
  {x : α} {m : Memory} {k : Code} {vs : Stack}
  {post cleanup : β → Memory → Prop} {expected : β} {allowance : Nat}

/-- A completed segment ends at the specified continuation. The client
chooses the result, frame/cleanup requirements and exact cost *before*
selecting an annotation. -/
def Traversal (p : Program) (s : Stmt) (m : Memory) (k : Code) (vs : Stack)
    (expected : β) (allowance : Nat) (post cleanup : β → Memory → Prop) : Prop :=
  ∃ out, post expected out ∧ cleanup expected out ∧
    out.blocks.size = m.blocks.size + allowance ∧ out.blocks.size ≤ 2^31 ∧
    To p (.live (.exec s :: k) vs m) (.live k vs out)

namespace Plan

structure Live (P : Plan α β) (a : α) (u : Memory) : Prop where
  holds : P.valid a u
  owns : P.footprint a u
  room : u.blocks.size + P.slots a ≤ 2^31

structure Seen (P : Plan α β) (a : α) (u : Memory) (flag : Bool) (v : Memory) : Prop
    extends P.Live a u where
  checked : P.tested a u flag v

structure Advanced (P : Plan α β) (a : α) (u v : Memory) (b : α) (w : Memory) : Prop
    extends P.Seen a u true v where
  change : P.move a u v b w

/-- `pos` belongs to a checked definition in `p`. A continuing step
must account for the storage spent by *both* the guard and the body.
The final guard may stop at any rank and has a separate charge. -/
theorem run {d : Definition p} (pos : LoopSite d) (P : Plan α β) (start : α)
    (anchor : pos.statement = .loop test step .skip true)
    (phase : Object.Ordinary k)
    (initiation : P.valid start m)
    (footprint : P.footprint start m)
    (initialValue : P.value start = expected)
    (initialCost : P.slots start = allowance)
    (room : m.blocks.size + allowance ≤ 2^31)
    (guard : ∀ a u, P.Live a u →
      ∃ flag v, P.tested a u flag v ∧ OrdinaryEval p test u (boolean flag) v)
    (body : ∀ a u v, P.Seen a u true v →
      ∃ b w, CheckedExec p step v w ∧ P.move a u v b w)
    (preservation : ∀ a u v b w, P.Advanced a u v b w → P.valid b w)
    (frame : ∀ a u v b w, P.Advanced a u v b w → P.footprint b w)
    (progress : ∀ a u v b w, P.Advanced a u v b w → P.rank b < P.rank a)
    (result : ∀ a u v b w, P.Advanced a u v b w → P.value b = P.value a)
    (cost : ∀ a u v b w, P.Advanced a u v b w →
      w.blocks.size + P.slots b = u.blocks.size + P.slots a)
    (exit : ∀ a u v, P.Seen a u false v → post (P.value a) v)
    (release : ∀ a u v, P.Seen a u false v → cleanup (P.value a) v)
    (finalCost : ∀ a u v, P.Seen a u false v → v.blocks.size = u.blocks.size + P.slots a) :
    Traversal p (.loop test step .skip true) m k vs expected allowance post cleanup := by
  subst expected allowance
  have initial : P.Live start m := ⟨initiation,footprint,room⟩
  have proof := While.account (p := p) (test := test) (body := step) (vs := vs)
    P.Live P.rank P.slots P.value P.tested (fun r out => post r out ∧ cleanup r out)
    phase initial guard
  have advance : ∀ a u v, P.Live a u → P.tested a u true v →
      ∃ b w, CheckedExec p step v w ∧ P.Live b w ∧ P.rank b < P.rank a ∧
        P.value b = P.value a ∧ w.blocks.size + P.slots b = u.blocks.size + P.slots a := by
    intro a u v live tested
    obtain ⟨b,w,path,move⟩ := body _ _ _ ⟨live,tested⟩
    have continued : P.Advanced a u v b w := ⟨⟨live,tested⟩,move⟩
    have balance := cost _ _ _ _ _ continued
    exact ⟨b,w,path,⟨preservation _ _ _ _ _ continued,frame _ _ _ _ _ continued,
      Nat.le_trans (Nat.le_of_eq balance) live.room⟩,progress _ _ _ _ _ continued,result _ _ _ _ _ continued,balance⟩
  obtain ⟨out,⟨final,released⟩,paid,path⟩ := proof advance (fun a u v live stop =>
    ⟨⟨exit _ _ _ ⟨live,stop⟩,release _ _ _ ⟨live,stop⟩⟩,finalCost _ _ _ ⟨live,stop⟩⟩)
  have launch : To p (.live (.exec pos.statement :: k) vs m)
      (.live (loopTest test step .skip ++ k) vs m) := by
    rw [anchor]
    exact Segment.one rfl rfl
  rw [anchor] at launch
  exact ⟨out,final,released,paid,Nat.le_trans (Nat.le_of_eq paid) room,launch.trans path⟩

end Plan
end Theseus.Framework.VC
