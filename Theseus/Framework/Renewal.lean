import Theseus.ReplacementLaws
import Theseus.Framework.Settle
import Theseus.Framework.Store
import Theseus.Logic.ReturnRules

/-! Replacement of a complete automatic integer at an expression boundary.
A designation can name its owner or an alias. Even a literal initializer is
evaluated after reservation, when the old value is no longer readable. -/
noncomputable section
namespace Theseus.Framework
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {d : Definition p} {γ : GName} {m gap out : Memory}
  {a : Addr} {b : Block} {id : String} {v w : Value} {g : Nat}

structure PlacementSite (d : Definition p) where
  atSite : Position d
  info : Info
  name : String
  arg : Option Expr
  found : atSite.statement = .eval (.place info name arg) ∨
    ∃ x, atSite.statement = .seq [.decl x (.place info name arg)]

def Position.placement (pos : Position d) : Except (List String) (PlacementSite d) :=
  match h : pos.statement with
  | .eval (.place i name arg) => .ok ⟨pos,i,name,arg,.inl h⟩
  | .seq [.decl x (.place i name arg)] => .ok ⟨pos,i,name,arg,.inr ⟨x,h⟩⟩
  | _ => .error ["expected scalar placement expression in", d.key, toString pos.index]

def PlacementSite.expression (s : PlacementSite d) : Expr :=
  .place s.info s.name s.arg

namespace Renewal

/-- A proved initializer preserves memory while computing its value.
The default case makes the replacement live, with no readable payload. -/
inductive Initializes (p : Program) (gap : Memory) : Option Expr → Value → Prop
  | vacuous : Initializes p gap none .uninit
  | number {e : Expr} {n : Int} (read : Eval p e gap (.num n) gap) :
      Initializes p gap (some e) (.num n)

variable {s : PlacementSite d}

theorem Initializes.shape {e : Option Expr} (h : Initializes p gap e w) :
    Shape .int w := by cases h <;> trivial

theorem evaluate (binding : m.lookup s.name = .ok (.loc a))
    (reserve : m.changeScalar id .reuse = .ok (gap,a))
    (initial : Initializes p gap s.arg w)
    (publish : gap.initScalar a w = .ok out) :
    Eval p s.expression m (.ptr a) out := by
  have select := Memory.selectedTransition_iff.mp (Memory.selected_success_iff.mpr ⟨binding,reserve⟩)
  intro k vs
  have finish : To p (.live (.initLocal s.info ⟨id,.int,false⟩ a :: .push (.ptr a) :: k)
      (w :: vs) gap) (.live k (.ptr a :: vs) out) :=
    (Arguments.initInt publish).trans (Segment.one rfl rfl)
  unfold PlacementSite.expression
  generalize s.arg = init at initial ⊢
  cases initial with
  | vacuous =>
    refine To.step ?_ rfl finish
    change [placementCode s.info s.name none k vs m] = _
    simp [placementCode,select]
  | @number e n read =>
    refine To.step ?_ rfl ((read (.commitPlacement s.info id a :: k) vs).trans (To.step rfl rfl finish))
    change [placementCode s.info s.name (some e) k vs m] = _
    simp [placementCode,select]

/-- The silent scalar update has a lifetime gap. All other allocations
and names survive, apart from the deliberately changed contents at a. -/
structure Published (m out : Memory) (id : String) (a : Addr) (g : Nat) (w : Value) : Prop where
  reserved : ∃ gap, m.changeScalar id .reuse = .ok (gap,a) ∧
    gap.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    gap.initScalar a w = .ok out
  generation : out.liveScalar? id = some (a,g+1)
  frame : Memory.SlotFrame m out a
  address : out.address (.loc a) = .ok (.ptr a)
  load : out.load (.loc a) = match w with
    | .uninit => .error (.ub "read of indeterminate value")
    | value => .ok value

theorem Published.stale {ph : Phase} (h : Published m out id a g w) :
    heap γ out ∗ cell γ a g .int ph v ⊢ False := by
  have live := h.generation
  rcases hs : out.intSlot? id with _ | ⟨addr,c⟩ <;> simp [Memory.liveScalar?,hs] at live
  obtain ⟨_,rfl,gen⟩ := live
  exact wrong_generation (Memory.intSlot_iff.mp hs).block (by omega)

theorem published (slot : Memory.IntSlot m id a b)
    (reserve : m.changeScalar id .reuse = .ok (gap,a))
    (init : gap.initScalar a w = .ok out)
    {arg : Option Expr} (initial : Initializes p gap arg w) :
    Published m out id a b.generation w := by
  have gapRead := (Memory.changeScalar_gap reserve .unit).2.2.1
  cases initial with
  | vacuous =>
    obtain ⟨_,_,prior,done,gen,fr,addr,read⟩ := Memory.default_replacement reserve
    cases Option.some.inj (Option.some.inj (slot.block.symm.trans prior.block))
    rw [init] at done
    cases done
    exact ⟨⟨_,reserve,gapRead,init⟩,gen,fr,addr,read⟩
  | @number _ n _ =>
    obtain ⟨_,_,prior,done,gen,fr,addr,read⟩ := Memory.transparent_replacement reserve n
    cases Option.some.inj (Option.some.inj (slot.block.symm.trans prior.block))
    rw [init] at done
    cases done
    exact ⟨⟨_,reserve,gapRead,init⟩,gen,fr,addr,read⟩

/-- Open contract at the selected expression, including the exact return
pointer and old-to-new generation relation. The result resources are named
separately to make missing or stale ownership visible. -/
def Proves (s : PlacementSite d) (γ : GName) (m : Memory) (id : String)
    (a : Addr) (g : Nat) (w : Value) (P R : Assertion) : Prop :=
  Expression γ p s.expression m P (fun e out events =>
    iprop(⌜e = .value (.ptr a) ∧ events = [] ∧ Published m out id a g w⌝ ∗ R))

theorem renew {P R F : Assertion} {ph : Phase}
    (slot : Memory.IntSlot m id a b)
    (binding : m.lookup s.name = .ok (.loc a)) (phase : b.phase = ph)
    (ready : ph = .live ∨ ph = .ended)
    (prepare : ∀ gap, m.changeScalar id .reuse = .ok (gap,a) → Initializes p gap s.arg w)
    (take : ∃ v, Take P (cell γ a b.generation .int ph v) F)
    (restore : cell γ a (b.generation + 1) .int .live w ∗ F ⊢ R) :
    Proves s γ m id a b.generation w P R := by
  obtain ⟨v,take⟩ := take
  have reserve := Memory.scalarTransition_iff.mp (Memory.ScalarTransition.reuse slot (phase.symm ▸ ready))
  obtain ⟨_,_,before,reserved,_,state,gen,_⟩ := Memory.changeScalar_spec reserve
  cases Option.some.inj (Option.some.inj (slot.block.symm.trans before.block))
  simp only [↓reduceIte] at state gen
  have fresh := prepare _ reserve
  have change := transition (γ := γ) (ph := ph) (v := v) (g := b.generation) reserve slot
  simp only [↓reduceIte] at change
  obtain ⟨after,init,issue⟩ := init_slot (γ := γ) reserved state fresh.shape
  rw [gen] at issue
  have run := evaluate binding reserve fresh init
  intro k vs
  apply Rule.lift (exit := .value (.ptr a)) (out := after) (run k vs)
  iintro ⟨W,H⟩
  unfold Take at take
  ihave ⟨C,F⟩ := take $$ H
  imod change $$ [$W $C] with ⟨W,C⟩
  imod issue $$ [$W $C] with ⟨W,C⟩
  imodintro
  iframe W
  ihave R := restore $$ [$C $F]
  iframe R
  ipureintro
  exact ⟨rfl,rfl,published slot reserve init fresh⟩

end Renewal
end Theseus.Framework
