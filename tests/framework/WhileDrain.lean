import Theseus.Framework.WhileMode
import Theseus.Framework.SelectionMode
import Theseus.Applications.ChainAccess
import Theseus.Library.IntList.Library

namespace WhileDrain
open Theseus Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open Applications.Nodes

def method := cpp_select% (definition library clearName)
def site := cpp_select% (loopSite method 0)

structure Stage where
  source : Memory
  pending : List Node
  paid : Nat

inductive Removal (s : Site) : Stage → Memory → Memory → Stage → Memory → Prop where
  | first (m : Memory) (n : Node) (xs : List Node) (r : Nat) :
      Removal s ⟨m,n::xs,r⟩ (shell m s r) (shell m s r)
        ⟨detach m s n xs,xs,r+1⟩ (shell (detach m s n xs) s (r+1))

def count (cap : Nat) (a : Stage) := a.paid + a.pending.length = cap

def reclaim (s : Site) (phase : Phase) (final : Memory) (cap : Nat) : Plan Stage Memory where
  valid a _ := count cap a ∧ drain a.source s a.pending = final
  footprint a u :=
    u = shell a.source s a.paid ∧ Ready a.source s a.pending phase ∧ IntList.Guarded a.source
  rank a := a.pending.length
  slots a := a.pending.length
  value a := drain a.source s a.pending
  tested a u flag v := flag = (!a.pending.isEmpty) ∧ v = u
  move := Removal s

variable {m : Memory} {s : Site} {xs : List Node} {phase : Phase} {k : Code} {vs : Stack}

private theorem plain {p : Program} {s : Stmt} {u v : Memory} (path : Exec p s u v) :
    CheckedExec p s u v := fun k vs _ => path k vs

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

set_option theseus.traceVC true in
theorem clear (h : Ready m s xs phase) (ok : phase = .live ∨ phase = .destroying)
    (g : IntList.Guarded m) (room : m.blocks.size + 1 + xs.length ≤ 2^31)
    (ordinary : Object.Ordinary k) :
    Traversal library site.statement (shell m s 0) k vs (drain m s xs) xs.length
      (fun final out => out = shell final s xs.length)
      (fun _ out => Ready out s [] phase ∧ ∀ j, IntList.inside xs j → out.blocks[j]? = some none) := by
  cpp_vc_while site using (reclaim s phase (drain m s xs) xs.length) (Stage.mk m xs 0)
  cpp_report
  fail_if_success cpp_replay "while.absent" => rfl
  fail_if_success (cpp_replay "while.initialValue" => rfl); done
  cpp_vc_auto
  cpp_replay "while.initiation" =>
    exact ⟨Nat.zero_add _,rfl⟩
  cpp_replay "while.footprint" =>
    exact ⟨rfl,h,g⟩
  cpp_replay "while.room" =>
    simpa only [shell,enter_size,padded_size,frame_size,Method.Arg.cost,Nat.add_zero] using room
  cpp_replay "while.guard" =>
    rintro ⟨u,ys,r⟩ _ live
    obtain ⟨rfl,ready,valid⟩ := live.owns
    refine ⟨!ys.isEmpty,shell u s r,⟨rfl,rfl⟩,OrdinaryEval.plain ?_⟩
    have frame := exposed ready r
    have cur := frame.inside ready ok
    apply NullTest.nonempty (base (frame.ready ready).chain) (frame.guard valid) rfl (fun _ _ => rfl)
    · exact (receiver cur).read cur.head (by intro eq; cases eq)
    · exact Eval.cast Eval.lit (by decide) rfl
  cpp_replay "while.body" =>
    rintro ⟨u,ys,r⟩ _ _ seen
    have room := seen.room
    obtain ⟨rfl,ready,valid⟩ := seen.owns
    obtain ⟨tested,rfl⟩ := seen.checked
    cases ys with
    | nil => contradiction
    | cons node ys =>
      refine ⟨_,_,plain ?_,Removal.first u node ys r⟩
      have frame := exposed ready r
      simp only [reclaim,List.length_cons] at room
      apply Flow.withPointer (mid := shell (detach u s node ys) s r) (a := node.loc)
        (by change (shell u s r).blocks.size < 2^31; omega) (nz frame)
      · refine (receiver ((frame.place ?_ _).inside ready ok)).read
          (PointerLocal.slot _ _ (frame.slot ready.headSlot)) (by intro eq; cases eq)
        decide
      apply Flow.next
      · refine (receiver ((frame.place ?_ _).inside ready ok)).write (z := .ptr (top ys))
          (PointerLocal.slot _ _ (frame.slot ready.headSlot)) ?_
        · decide
        apply readMember (PointerLocal.read (nz frame) frame.self.runtime)
        · refine (saved (count := r) ready ok ?_).2.designate; decide
        · refine (saved (count := r) ready ok ?_).2.link; decide
        · refine (saved (count := r) ready ok ?_).2.next; decide
        · intro eq; cases eq
      erw [moved ready]
      apply Flow.next
      · apply Exec.discard
        apply NodeAt.delete (reach ready r _)
        exact PointerLocal.read (nz (exposed ready.advance r)) (exposed ready.advance r).self.runtime
      exact Flow.endAt (freed ready)
  cpp_replay "while.preservation" =>
    intro a u v b z proof
    obtain ⟨tracked,final⟩ := proof.holds
    have step : Removal s a u v b z := proof.change
    cases step
    refine ⟨?_,final⟩
    simp only [count,List.length_cons] at tracked ⊢
    omega
  cpp_replay "while.frame" =>
    intro a u v b z proof
    have step : Removal s a u v b z := proof.change
    cases step
    obtain ⟨_,ready,valid⟩ := proof.owns
    exact ⟨rfl,ready.detach,ready.detach_guard valid⟩
  cpp_replay "while.progress" =>
    intro a u v b z proof
    have step : Removal s a u v b z := proof.change
    cases step
    exact Nat.lt_succ_self _
  cpp_replay "while.result" =>
    intro a u v b z proof
    have step : Removal s a u v b z := proof.change
    cases step
    rfl
  cpp_replay "while.cost" =>
    intro a u v b z proof
    have step : Removal s a u v b z := proof.change
    cases step
    simp only [reclaim,List.length_cons,shell,enter_size,padded_size,frame_size,detach.size]
    omega
  cpp_replay "while.exit" =>
    rintro ⟨u,ys,r⟩ _ _ seen
    obtain ⟨rfl,_⟩ := seen.owns
    obtain ⟨stop,rfl⟩ := seen.checked
    cases ys with
    | cons => contradiction
    | nil =>
      have tracked := seen.holds.1
      change shell u s r = shell u s xs.length
      simp only [count,List.length_nil,Nat.add_zero] at tracked
      rw [tracked]
  cpp_replay "while.cleanup" =>
    rintro ⟨u,ys,r⟩ _ _ seen
    obtain ⟨rfl,_⟩ := seen.owns
    obtain ⟨stop,rfl⟩ := seen.checked
    cases ys with
    | cons => contradiction
    | nil =>
      have eq : u = drain m s xs := seen.holds.2
      change Ready (shell u s r) s [] phase ∧ ∀ j, IntList.inside xs j →
        (shell u s r).blocks[j]? = some none
      rw [eq]
      have restored := exposed h.drain r
      refine ⟨restored.ready h.drain,?_⟩
      intro j own
      have dead := h.dead own
      exact (restored.prior _ (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  cpp_replay "while.finalCost" =>
    rintro ⟨u,ys,r⟩ _ _ seen
    obtain ⟨stop,rfl⟩ := seen.checked
    cases ys <;> first | contradiction | rfl

end WhileDrain
