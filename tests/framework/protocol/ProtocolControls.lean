import ProtocolExamples

namespace ProtocolCheck.Controls
open Theseus Framework Library Library.Concurrent FIFO Examples

theorem noCreditedWait : waiting.countP Protocol.Counters.isCommit ≠ 1 ∧
    price waiting ≠ 1 ∧ (read waiting).current ≠ [10] := by decide +kernel

theorem noLostFailure : (first true).countP Protocol.Counters.isCommit ≠ 0 ∧
    price (first true) ≠ 0 ∧ remaining (read (first true)).workers ≠ 4 := by decide +kernel

theorem noReturnCharge : price reversed ≠ price both + 1 := by decide +kernel

theorem startsAtZero : ((read []).workers false).seq ≠ 1 ∧
    ((read []).workers true).seq ≠ 1 ∧ ((read []).workers true).last ≠ 0 := by decide +kernel

/-- Once a key contains a commitment, waiting on a second invocation
    at that same key cannot satisfy the launch constructors. -/
theorem noDuplicate {O A X : Type} {c : Source O A} {d : Model O A X}
    {prefixLog middle tail : Log O A} {x : X} {ws : Workers O A}
    {t : Bool} {j : Nat} {a : A} {op : O} {old : Int} :
    ¬Trace c d ws (((prefixLog ++ [.commit t j a]) ++ middle) ++ [.call t j old op] ++ tail) x := by
  intro trace
  have call := Protocol.eventAt (h:=(prefixLog ++ [.commit t j a]) ++ middle) (e:=.call t j old op) trace
  obtain ⟨before,_,_⟩ := Protocol.prefixLaw
    (h:=(prefixLog ++ [.commit t j a]) ++ middle) (suffix:=[.call t j old op] ++ tail)
    (by simpa only [List.append_assoc] using trace)
  have paid := Protocol.eventAt (h:=prefixLog) (e:=.commit t j a) (tail:=middle) before
  obtain ⟨o,z,v,_,_,_,saved,_⟩ := paid
  have preserved := (Protocol.prefixLaw (h:=prefixLog ++ [.commit t j a]) before).2.2 t j
  rw [saved] at preserved
  obtain ⟨_,present,_⟩ := preserved.saved
  cases call.2.2.1.symm.trans present

theorem wrongOutput {m : Memory} {t : Bool} {own other : Int}
    (localRead : m.load (.loc (Setup.parallel.out t)) = .ok (.num own))
    (peerRead : m.load (.loc (Setup.parallel.out (!t))) = .ok (.num other))
    (different : own ≠ other) :
    parallel.observe t .pop (boolean false) m ≠ parallel.observe (!t) .pop (boolean false) m := by
  intro eq
  have changed := (pop_observe localRead false).symm.trans (eq.trans (pop_observe peerRead false))
  exact different (Prod.mk.inj (Option.some.inj changed)).2

theorem wrongAnswer :
    ¬Protocol.Allows (model 1) (read (first true)) (.ret true 0 (.popped false 10)) := by
  intro yes
  have step := Protocol.records (Protocol.track failed) yes
  obtain ⟨op,old,z,prior,_⟩ := step
  cases prior

theorem noOldPayload :
    (read both).index false 0 = some (.saved (.push 10) 123 (.pushed true) 123 false) ∧
    (read both).current ≠ [10] := ⟨rfl,by decide +kernel⟩

theorem otherLocked {s next : Race.Control} {t : Bool} (held : s.owner = some t) :
    ¬Race.Next s (.lock (!t)) next ∧ ¬Race.Next s (.unlock (!t)) next := by
  constructor
  · intro bad
    cases bad with | lock _ free => cases held.symm.trans free
  · intro bad
    cases bad with
    | unlock same =>
      have wrong := Option.some.inj (held.symm.trans same)
      cases t <;> cases wrong


def swapped : Log Op Answer :=
  [.call true 0 123 .pop,.call false 0 123 (.push 10)]

theorem swappedValid : Trace parallel (model 1) (read swapped).workers swapped [] := by
  have start := Trace.empty (c:=parallel) (d:=model 1)
  have r := start.call (t:=true) (op:=.pop) (os:=[.push 20]) rfl rfl
  exact r.call (t:=false) (op:=.push 10) (os:=[.pop]) rfl rfl

theorem noSplice :
    (read waiting).workers = (read swapped).workers ∧
    (read waiting).current = (read swapped).current ∧
    ¬Protocol.Extension (model 1) (read swapped) [.commit false 0 (.pushed true)]
      (read (first false)) := by
  refine ⟨?_,rfl,?_⟩
  · funext t
    cases t <;> rfl
  · intro wrong
    have mismatch := congrArg List.head? wrong.exact.2
    cases mismatch

/-- Same abstract queue and distinct pending output cells. -/
theorem wrongBoundary :
    (read waiting).current = (read both).current ∧
    ((read waiting).workers true).last ≠ ((read both).workers true).last ∧
    ¬Protocol.Extension (model 1) (read waiting)
      [.ret true 0 (.popped true 10),.ret false 0 (.pushed true)] (read reversed) := by
  refine ⟨rfl,by decide +kernel,?_⟩
  intro wrong
  have mismatch := congrArg (fun u => (u.workers true).last) wrong.exact.1
  cases mismatch

open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem preserveOuter {O A X : Type} {r : Resources X} {γ : GName} {x : X}
    {ws : Workers O A} {m : Memory} {t : Bool} {a : A} {z : Int} (F : Assertion) :
    heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t z ∗
      r.localOwn γ (!t) (ws (!t)).last ∗ r.frame γ ∗ F ⊢
      r.both γ x (update ws t ((ws t).save a z)) m ∗ F := by
  have combine := Resources.combine (r:=r) (γ:=γ) (m:=m) (x:=x) (ws:=ws)
    (t:=t) (a:=a) (z:=z)
  fail_if_success exact combine
  fail_if_success
    have lost : heap γ m ∗ r.shared γ x m ∗ r.localOwn γ t z ∗
        r.localOwn γ (!t) (ws (!t)).last ⊢ r.both γ x (update ws t ((ws t).save a z)) m := combine
  iintro ⟨W,S,L,R,B,F⟩
  ihave H := combine $$ [$W $S $L $R $B]
  iframe

end ProtocolCheck.Controls
