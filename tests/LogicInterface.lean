import Theseus.Framework.ScalarPack
import Theseus.Framework.DischargePlan
import Theseus.Framework.DiscoverFailure
import Theseus.Framework.JointLoop
import Theseus.Framework.Transport
import Theseus.Framework.Revalidate
import Theseus.Framework.Pure
import Theseus.Framework.Automatic.Series
import Theseus.Framework.BoundaryMode
import Theseus.Framework.Automatic.Gate
import Theseus.Framework
import Theseus.Logic
import Theseus.Logic.Programs

open Theseus Theseus.Logic

-- The caller can recover all the scalar bounds without choosing
-- a specific order for parameter binding or expression evaluation.
open Framework.Buffer.Scalar in
example {p : Program} (d : Framework.Definition p) (a : Addr) (len : Nat)
    {n : Nat} (roles : List (Pack.Role n)) (x : Extras n)
    (binding : Pack.Valid d roles)
    (actual : ∀ z, Value.num z ∈ (Pack.layout d roles a len x).map Arg.value → Fits z) :
    Fits len ∧ ∀ i, Fits (x i) :=
  (Pack.bounds d roles binding a len x).mp actual

-- A changed target is rejected before consuming the original hypothesis.
example (x : Int) : Fits x → -2147483648 ≤ x ∧ x ≤ 2147483647 := by
  fail_if_success
    cpp_discharge against (Fits x → -2147483648 ≤ x ∧ x < 2147483647)
    | intro h | constructor | exact h.1
  cpp_discharge against (Fits x → -2147483648 ≤ x ∧ x ≤ 2147483647)
  | intro h | constructor | (unfold Fits at h; omega)

open Framework.Buffer.Discovery.Failure in
example (q : Framework.Buffer.Discovery.Failure.Trial) (v : List Int) (witness : check q v = true) : ¬ Valid q :=
  refute (sound witness)

open Framework.Buffer.Scalar in
example (d : Framework.Definition p) (a : Addr) (n : Nat) (x y : Int) :
    (layoutOf (α := Int × Int) d (fun b size extra => [.int extra.1,.ptr b,.int size,.int extra.2])
      a n (x,y)).map Arg.value = [.num x,.ptr a,.num n,.num y] := rfl

open Framework.Buffer.Scalar in
example (m : Memory) (runtime : m.constantFloor = none) (nz : 0 < m.blocks.size) :
    ∃ v : View, v.caller = m ∧ v.base = ⟨0,0⟩ ∧ v.xs = [] :=
  ⟨⟨m,⟨0,0⟩,[],runtime,nz,by simp⟩,rfl,rfl,rfl⟩

-- Syntax evidence includes the callee and the initializer.
example : True := by
  have _loop : LoopSyntax bumpMany "bump_many" "bump" := by cpp_check_loop
  have _main : LoopMainSyntax bumpManyPrefix "bump_many" 38 2 := by cpp_check_counted_main
  fail_if_success have : LoopSyntax bumpMany "bump_many" "wrong" := by cpp_check_loop
  fail_if_success have : LoopMainSyntax bumpManyPrefix "bump_many" 39 2 := by cpp_check_counted_main
  trivial

-- Without the upper bound the generated range condition remains open.
example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref reference "bump" [n ↦ n+1] returns n+1 := by
  cpp_function
  cpp_store
  · guard_target = Fits (n+1)
    fail_if_success (clear upper; cpp_range)
    cpp_range
  cpp_return <;> rfl

-- The selected frame cannot be the argument itself.
example (spec : cpp_ref reference "bump" [40 ↦ 41] returns 41) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_main
  cpp_local x
  fail_if_success cpp_use spec framing x
  cpp_use spec
  cpp_finish

-- A different body can also be proved directly through the scalar API.
example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref bumpManyPrefix "bump" [n ↦ n+1] returns n+1 := by
  cpp_function
  cpp_return
  guard_target = Fits (n+1)
  cpp_range

-- A scalar-mode proof requires the caller's canonical cell. It must be
-- possible to use that proof directly at the symbolic loop step.
example (p : Program) (source : LoopSyntax p "bump_many" "bump")
    (inc : ∀ n : Int, Fits n → n < 2147483647 →
      cpp_ref p "bump" [n ↦ n+1] returns n+1) : ManySpec p := by
  obtain ⟨d, code, fn, callee⟩ := source
  intro n k fits nonneg bound finish
  change CountEffect p (countedName "bump_many") n k (n+k)
  rw [← fn]
  cpp_loop (counted_loop_canonical code fits nonneg bound) invariant (fun r => n + k - r)
  · guard_target = n + k - ↑k.toNat = n
    omega
  · omega
  · intro r within
    rw [callee, show n + k - (r : Int) = n + k - (↑(r+1) : Int) + 1 by omega]
    exact inc (n + k - ↑(r+1)) (by cpp_range) (by cpp_range)

-- The generic rules are exported without importing container bodies.
#check Indexed.eval_compound
#check Indexed.eval_increase
#check Indexed.eval_subtract
#check Iter.Span.dereference
#check Iter.Span.increment
#check Iter.borrow.retired
#check Iter.borrow.replaced
#check Indexed.Invocation.template2
#check Iter.borrow.slots
#check Indexed.Range.distance
#check Indexed.Certified.segment
#check Indexed.Certified.rule
#check Indexed.Method.segment
#check Indexed.Method.rule
#check Source.Body.invoke
#check Arguments.member
#check Arguments.ctor3_last
#check Indexed.finish_assign
#check Indexed.assign_after
#check Segment.reorder
#check Segment.call2
#check Indexed.OrdinaryEval.assign
#check Indexed.region.exchange
#check Arguments.ctor2_first
#check Arguments.ctor3_last

-- Selection, a paused execution and a resumed proof against the same import.
#check Framework.Definition.link
#check Framework.Layout.member
#check Framework.Definition.signature_link
#check Framework.Definition.refSpec

example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref reference "bump" [n ↦ n+1] returns n+1 := by
  cpp_enter
  cpp_step
  · guard_target = Fits (n+1)
    fail_if_success (clear upper; cpp_range)
    cpp_range
  cpp_resume

example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref reference "bump" [n ↦ n+1] returns n+1 := by
  fail_if_success have : RefSpec reference "missing" n (n+1) (n+1) := by cpp_verify
  fail_if_success have : RefSpec reference "bump" n (n+1) n := by cpp_verify
  cpp_verify

#check Framework.Boundary.Verified.stopped
#check Framework.Boundary.Verified.caught

-- A skipped operand requires neither its evaluation nor any additional cost.
open Framework.Automatic in
example {α : Type} {L : Ledger α} {xs ys : List α} {n cost : Nat}
    {p : Program} {i : Info} {a b : Expr}
    (first : Expression L p xs n a (boolean false) ys cost) :
    Expression L p xs n (.binary i "&&" a b) (boolean false) ys cost :=
  Expression.gate false first .short

-- Even with a known source literal the machine conversion must be justified.
open Framework.Automatic in
example {α : Type} {L : Ledger α} {xs : List α} {n : Nat}
    {p : Program} {i : Info} {z : Int} (same : literal i z = .num z) :
    Expression L p xs n (.lit i z) (.num z) xs 0 :=
  Expression.literalInt same

-- An implementation package must use a common realization. A link for
-- another program cannot discharge this goal.
open Framework.Automatic in
example {σ : Type} {D : Class.Shape σ} {action : Class.Unary σ} {ask : Class.Observer σ}
    {h p other : Program} (link : Header.Linked h p) (_foreign : Header.Linked h other)
    (view : Class.Realization D) (cleanup : WithInt p (Class.table view))
    (start : Class.DefaultCtor p view) (update : Class.IntCall p view action)
    (inspect : Class.Query p view ask) :
    ∃ V : Class.Realization D, WithInt p (Class.table V) ∧ Class.DefaultCtor p V ∧
      Class.IntCall p V action ∧ Class.Query p V ask := by
  fail_if_success cpp_enter using _foreign
  cpp_enter using link
  case view => exact view
  case cleanup => exact cleanup
  case initial => exact start
  case update => exact update
  case inspect => exact inspect

-- The strict guard and the signed bound on the limit imply room for bump.
-- Replaying the sum cancels the limit before the scalar store.
open Framework.Pure in
example (n limit : Int) (fit : Fits n) (inside : n < limit) (bound : limit ≤ 2147483647) :
    cpp_ref reference "bump" [n ↦ n+1] returns n+1 := by
  cpp_function
  cpp_store
  · guard_target = Fits (n+1)
    have facts : Valid ⟨n,limit,0⟩ [⟨-1,1,0,-1⟩, ⟨0,-1,0,2147483647⟩] := by
      simp [Valid,Affine.Holds,Affine.eval]
      omega
    have room := Linear.replay (goal := ⟨-1,0,0,2147483646⟩)
      (t := .add (.cite 0) (.cite 1)) facts (by decide)
    clear inside bound facts
    simp [Affine.Holds,Affine.eval] at room
    unfold Fits at fit ⊢
    omega
  cpp_return <;> rfl

-- Replacing < by ≤ admits n = limit = INT_MAX. No certificate can
-- establish the same signed increment bound under this weaker guard.
open Framework.Pure in
example (t : Linear) :
    Linear.check [⟨-1,1,0,0⟩, ⟨0,-1,0,2147483647⟩] ⟨-1,0,0,2147483646⟩ t = false := by
  have facts : Valid ⟨2147483647,2147483647,0⟩
      [⟨-1,1,0,0⟩, ⟨0,-1,0,2147483647⟩] := by
    simp [Valid,Affine.Holds,Affine.eval]
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad := Linear.replay facts ok
  simp [Affine.Holds,Affine.eval] at bad
