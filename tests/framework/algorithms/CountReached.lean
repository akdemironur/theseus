import CountAtSite
import CountSeries

/-! Compose the selected expressions without rebuilding caller storage.
Each call has its own reply on the stack before the expression statement
discards it. All silent paths are over the all-choices step relation. -/
namespace Theseus.Tests.CountStack
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection CountExpressions
open Library Logic Logic.Indexed Logic.Iter CoreLife RollbackTrace
open scoped Logic.Guard
open CountAtSite Validation

def reply (t : Kind) : Int := if t = .signed then 3 else 2
def cost (r : Mode) : Nat := if r = .raw then 2 else 15

def lookup (t : Kind) (r : Mode) (m : Memory) :=
  locate? (dict t r) m (varId t r 0) (varId t r 1) (key t) (values t)

def recover (t : Kind) (r : Mode) (m : Memory) (ok : (lookup t r m).isSome = true) :
    Site t r m := (lookup t r m).get ok

structure Round (t : Kind) (r : Mode) (k : Code) (m out : Memory)
    (arrayId cursor : Nat) : Prop where
  before : To Pair.a (.live (statement t r :: k) [] m)
    (.live (.drop :: k) [.num (reply t)] out)
  change : Changes m out (cost r) (· = cursor)
  ends : ∃ h : Site t r m, h.w.owner.block = arrayId ∧ h.w.it.field.block = cursor ∧
    h.w.first = 0 ∧ h.w.last = 4 ∧ ∃ b, Ready h.w out h.w.last b

variable {t : Kind} {r : Mode} {k : Code} {m out : Memory} {owner cursor : Nat}

theorem Round.next (h : Round t r k m out owner cursor) :
    To Pair.a (.live (statement t r :: k) [] m) (.live k [] out) :=
  h.before.trans (Segment.one rfl rfl)

theorem runOne (h : Site t r m) (phase : Object.Ordinary (.drop :: k))
    (arr : h.w.owner.block = owner) (index : h.w.it.field.block = cursor)
    (lo : h.w.first = 0) (hi : h.w.last = 4) :
    ∃ c, Round t r k m (after m cursor (cost r) c) owner cursor := by
  obtain ⟨mid,done,run⟩ := CountAtSite.evaluate (vs := []) h phase
  obtain ⟨c,eq⟩ := singleWrite done.change h.prepared.pointer.present
  have pay : (dict t r).slots (values t).length = cost r := by
    cases t <;> cases r <;> rfl
  have value : ((values t).count h.w.key : Int) = reply t := by
    rw [h.value]
    cases t <;> rfl
  rw [pay,value] at run
  have effect := done.change.trans (Changes.holes mid (cost r) (· = h.w.it.field.block))
  rw [Nat.zero_add,index] at effect
  obtain ⟨b,last⟩ := done.ends
  have ready : Ready h.w (Method.padded mid (cost r)) h.w.last b :=
    last.transport (fun _ lt => Object.holes_at lt _) last.pointer.runtime
  refine ⟨c,?_⟩
  have dest : Method.padded mid (cost r) = after m cursor (cost r) c := by
    rw [padded,eq,index]
    rfl
  rw [←dest]
  refine ⟨?_,effect,h,arr,index,lo,hi,b,ready⟩
  exact To.step (u := .live (.eval (expression t r) :: .drop :: k) [] m) rfl rfl run

def k4 := finishCode
def k3 := statement .unsigned .object :: k4
def k2 := statement .signed .object :: k3
def k1 := statement .unsigned .raw :: k2

set_option maxRecDepth 8192
set_option maxHeartbeats 600000

theorem firstCall : ∃ a, Round .signed .raw k1 setup (rawI a) 1 3 :=
  runOne (recover .signed .raw setup (by guard_eq)) (fun _ _ => rfl)
    (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)

theorem secondCall (a : Cells) : ∃ b, Round .unsigned .raw k2 (rawI a) (rawU a b) 2 5 :=
  runOne (recover .unsigned .raw (rawI a) (by guard_eq)) (fun _ _ => rfl)
    (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)

theorem thirdCall (a b : Cells) : ∃ c, Round .signed .object k3 (rawU a b) (objI a b c) 1 8 :=
  runOne (recover .signed .object (rawU a b) (by guard_eq)) (fun _ _ => rfl)
    (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)

theorem fourthCall (a b c : Cells) :
    ∃ d, Round .unsigned .object k4 (objI a b c) (objU a b c d) 2 12 :=
  runOne (recover .unsigned .object (objI a b c) (by guard_eq)) (fun _ _ => rfl)
    (by guard_eq) (by guard_eq) (by guard_eq) (by guard_eq)

def writes (j : Nat) : Prop := j = 3 ∨ j = 5 ∨ j = 8 ∨ j = 12

/-- Keep the intermediate observations in the theorem. The result of
instances alone cannot distinguish any of the four discarded replies. -/
structure Sequence (a b c d : Cells) : Prop where
  call1 : Round .signed .raw k1 setup (rawI a) 1 3
  call2 : Round .unsigned .raw k2 (rawI a) (rawU a b) 2 5
  call3 : Round .signed .object k3 (rawU a b) (objI a b c) 1 8
  call4 : Round .unsigned .object k4 (objI a b c) (objU a b c d) 2 12
  calls : Changes setup (objU a b c d) 34 writes
  cleanup : To Pair.a (.live finishCode [] (objU a b c d)) returned

theorem reached :
    (∃ a b c d, Sequence a b c d) ∧ To Pair.a entry returned ∧
      Walk Pair.a .all entry [] returned := by
  obtain ⟨a,ca⟩ := firstCall
  obtain ⟨b,cb⟩ := secondCall a
  obtain ⟨c,cc⟩ := thirdCall a b
  obtain ⟨d,cd⟩ := fourthCall a b c
  have cleanup := retireAll a b c d
  have path : To Pair.a entry returned :=
    preparedStack.trans (ca.next.trans (cb.next.trans (cc.next.trans (cd.next.trans cleanup))))
  have frame : Changes setup (objU a b c d) 34 writes :=
    (ca.change.widen (V := writes) (fun _ e => .inl e)).trans
      ((cb.change.widen (fun _ e => .inr (.inl e))).trans
        ((cc.change.widen (fun _ e => .inr (.inr (.inl e)))).trans
          (cd.change.widen (fun _ e => .inr (.inr (.inr e))))))
  exact ⟨⟨a,b,c,d,ca,cb,cc,cd,frame,cleanup⟩,path,LifetimeComposition.progress path⟩

/-- Place the first cursor at its sentinel. The original four-element
claim must fail there while the next pair must still resolve. -/
theorem noReplay :
    let post := rawI ((∅ : Cells).insert 0 (.ptr ⟨1,4⟩))
    (lookup .signed .raw post).isSome = false ∧
      (lookup .unsigned .raw post).isSome = true := by
  dsimp only
  constructor <;> guard_eq

#print axioms reached
#print axioms noReplay

end Theseus.Tests.CountStack
