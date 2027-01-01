import Witness
import Theseus.Run

/-! A defined forward deletion loop frees the same two copies and leaves
the original equal payloads intact. The error is which copy dies first. -/
namespace App
open Theseus RollbackTrace

namespace Forward

def initialStore := Witness.memory [10,10] 2 0
def call : Info := ⟨.void,.prvalue,"self_push.cpp:3:1"⟩
def start : State := .live [.invoke call symbol [0]] [.loc Witness.site.loc] initialStore
def actual := [temporary initialStore, copied initialStore 0, copied initialStore 1]

def containsInt (m : Memory) (v : Value) (n : Int) : Bool :=
  match m.load v with
  | .ok (.num x) => x == n
  | _ => false

-- Check the pending exception, both original payloads and the counter.
-- Every new block except the exception object must have been freed.
def inspect : State → Bool
  | .live [.propagate ⟨.int,.loc ex⟩] [] m =>
    containsInt m (.loc ex) 72 &&
    containsInt m (.loc Witness.plan.destroyed) 2 &&
    containsInt m (.loc Witness.plan.copies) 0 &&
    containsInt m (.loc (Witness.item [10,10] 0).payload) 10 &&
    containsInt m (.loc (Witness.item [10,10] 1).payload) 10 &&
    (List.range m.blocks.size).all (fun j =>
      j < initialStore.blocks.size || ex.block == j || m.blocks[j]?.join.isNone)
  | _ => false

def collect (p : Program) : Nat → State → Option (List Event)
  | 0, _ => none
  | n+1, s =>
    if inspect s then some []
    else (step p s).bind fun (_,t) => (collect p n t).map (observe s t ++ ·)

theorem sound {p : Program} {s : State} {events : List Event} {n : Nat}
    (h : collect p n s = some events) : ∃ t, Walk p .all s events t ∧ inspect t = true := by
  induction n generalizing s events with
  | zero => contradiction
  | succ n ih =>
    rw [collect] at h
    split at h
    · cases h
      exact ⟨_,.refl,by assumption⟩
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨_,t⟩,hs,w,hw,rfl⟩ := h
      obtain ⟨_,tail,ok⟩ := ih hw
      exact ⟨_,.cons (step_sound hs) tail,ok⟩

-- With the empty caller continuation, the next step after the cut
-- terminates. Its observation is empty, as is every subsequent stutter.
theorem prefixes {p : Program} {s t : State} {events : List Event}
    (path : Walk p .all s events t) (ok : inspect t = true) :
    ∃ ρ, Behavior.Run p s ρ ∧ ∀ n, observed ρ n <+: events := by
  induction path with
  | @refl last =>
    unfold inspect at ok
    split at ok
    · rename_i ex m
      let pending := State.live [.propagate ⟨.int,.loc ex⟩] [] m
      let stop := State.final (.terminated "no matching handler")
      let ρ : Nat → State := fun i => Nat.casesOn i pending (fun _ => stop)
      refine ⟨ρ, ⟨rfl, ?_⟩, ?_⟩
      · intro i
        cases i with
        | zero => exact .inl (step_sound (label := "terminate") rfl)
        | succ => exact .inr ⟨fun ⟨_,h⟩ => final_no_step .done h, rfl⟩
      · have empty (n : Nat) : observed (fun _ => stop) n = [] := by
          induction n with
          | zero => rfl
          | succ n ih => exact ih
        intro n
        cases n with
        | zero => exact List.nil_prefix
        | succ n =>
          change observed (fun _ => stop) n <+: []
          rw [empty]
          exact List.nil_prefix
    · contradiction
  | @cons x y w z step _ ih =>
    obtain ⟨ρ,run,prefixes⟩ := ih ok
    let σ : Nat → State := fun i => Nat.casesOn i x ρ
    refine ⟨σ, ⟨rfl, ?_⟩, ?_⟩
    · intro i
      cases i with
      | zero => exact .inl (show Step p .all x (ρ 0) from run.1.symm ▸ step)
      | succ i => exact run.2 i
    · intro n
      cases n with
      | zero => exact List.nil_prefix
      | succ n =>
        change observe x (ρ 0) ++ observed ρ n <+: observe x y ++ w
        obtain ⟨suffix,eq⟩ := prefixes n
        exact ⟨suffix,by rw [run.1,List.append_assoc,eq]⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 25000000 in
theorem concrete : collect program 2500 start = some actual := by decide +kernel

theorem wrong : ¬ rollback initialStore 2 <+: actual := by
  intro h
  have second := (List.prefix_iff_getElem.mp h).choose_spec 1 (by decide)
  have bad := RollbackTrace.Event.entered.inj second
  have eq := congrArg (fun t => t.addr.block) bad
  change initialStore.blocks.size + 19 + 7 * 1 = initialStore.blocks.size + 19 + 7 * 0 at eq
  omega

end Forward

open Forward

theorem result : Claim program := by
  intro good
  have valid : allowed [10,10] 2 0 := by simp [allowed,signed,Library.Mini.limit]
  have universal := (good.2 _ _ _ _ _ _ call [] [] [0] [.loc Witness.site.loc]
    valid (Witness.ready valid) Witness.ordinary rfl).2
  obtain ⟨_,walk,ok⟩ := sound concrete
  obtain ⟨ρ,run,segments⟩ := prefixes walk ok
  obtain ⟨n,_,effectsAtCut⟩ := universal ρ run
  rw [effects, ite_eq_left (by decide)] at effectsAtCut
  obtain ⟨_,_,_,word,_⟩ := effectsAtCut
  have part := segments n
  rw [word] at part
  exact wrong part

end App
