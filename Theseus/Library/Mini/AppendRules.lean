import Theseus.Library.Mini.AppendSuccess
import Theseus.Library.Mini.Exchange

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m : Memory} {s : Site} {q : State} {src : Item} {b c : Budget} {p : Program}
  {k : Code} {vs : Stack} {start : Theseus.State} {γ : GName}

theorem read_source (h : Ready m s q) (input : Input Tracked.Members m s q src) :
    Tracked.Members m q.plan src ∧ Fits src.value ∧ ∀ j, src.owns j → ¬q.plan.owns j := by
  rcases input with ⟨i,ok⟩|⟨borrow,fits,apart⟩
  · have mem := List.mem_of_getElem? ok
    exact ⟨Tracked.Members.dynamic (h.items src mem),h.layout.legal.representable _ mem,
      fun _ own => h.layout.external _ (.inr (.inr ⟨src,mem,own⟩))⟩
  · exact ⟨borrow,fits,fun j own hit => apart j own (.inr hit)⟩

theorem rollback {d : Nat} {code : Int} (h : Ready m s q) (plan : PlanAt m q.plan b)
    (failed : unwind p start m s q c d code k vs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b) k vs
      (fault concrete concretePlan γ m s q c d code) := by
  obtain ⟨mid,run,change,after,charged⟩ := failed
  let out := Dynamic.install mid (Dynamic.Rollback.errorBlock code)
  have keep (j) : Kept mid out j := by
    intro lt
    simp [out,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt]
  have next : Ready out s q := after.extend keep after.runtime
  have held : PlanAt out q.plan c := charged.transport (fun _ _ => keep _) after.runtime
  have nz : mid.blocks.size ≠ 0 := by
    have lt := (Array.getElem?_eq_some_iff.mp after.layout.vector.direct.present).choose
    omega
  refine Rule.lift (out := out) (exit := .raised (Catch.object mid.blocks.size)) (word := []) run ?_
  unfold fault
  iintro ⟨W,V⟩
  imod usingPlan.exchange h plan after charged (fun j hit => .inl hit)
    (fun j lt free => change.same _ lt (fun hit => free (.inr hit))) $$ [$W $V] with ⟨W,V⟩
  have issue := Catch.issue (γ := γ) (x := code) nz after.runtime
  rw [change.size] at issue
  imod issue $$ W with ⟨W,E⟩
  imodintro
  iframe
  ipureintro
  exact ⟨by rw [change.size],rfl,⟨mid,change,rfl⟩,next.layout,held.layout⟩

theorem implementation (link : Header.Linked library p) :
    Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b src k vs live valid input space legal ordinary room safe i order stack hd
  refine Rule.inspect (usingPlan.read (s := s) (q := q) (m := m) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  obtain ⟨borrow,fits,apart⟩ := read_source h input
  unfold post
  split
  · rename_i zero
    exact rollback h plan (denied link h plan borrow hd ordinary zero (by omega) (safe _))
  rename_i ok
  split
  · rename_i zero
    exact rollback h plan (failed link h plan borrow apart hd ordinary legal ok zero room (safe _))
  rename_i available
  obtain ⟨out,run,step,after,charged⟩ := success (i := i) link h plan borrow apart hd ordinary
    legal ok available space fits (by omega)
  refine Rule.lift (out := out) (exit := .value .unit) (word := []) run ?_
  have origin (j) (hit : (q.push (nextItem m src)).touches s j) :
      q.touches s j ∨ m.blocks.size ≤ j := by
    rcases State.touches_push.mp hit with old|new
    · exact .inl old
    simp only [nextItem,Item.owns] at new
    exact .inr (by omega)
  dsimp only [appended]
  iintro ⟨W,V⟩
  imod usingPlan.exchange h plan after charged origin step.same $$ [$W $V] with ⟨W,V⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,step,after.layout,charged.layout⟩

end Theseus.Library.Mini.Append
