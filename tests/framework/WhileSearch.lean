import Theseus.Framework.WhileMode
import Theseus.Applications.Seek.Selected
import Theseus.Applications.Seek.Traversal

namespace WhileSearch
open Theseus Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Applications.Seek.Operations

abbrev D := Selection.int4.template
def locs := (symbols .int4).locals .object
def method := cpp_select% (definition library (D.fn .object))
def site := cpp_select% (method.position 2)
def earlier := cpp_select% (method.position 1)
def raw := cpp_select% (loopSite (cpp_select% (definition library (D.fn .raw))) 2)
abbrev View := Applications.Seek.Operations.Position

variable {w : Window D} {m : Memory} {F : Nat → Memory}
  {k : Code} {vs : Stack} {xs : List Int}

inductive Shift (key : Int) (F : Nat → Memory) :
    View → Memory → Memory → View → Memory → Prop where
  | skip (i paid : Nat) (x : Int) (xs : List Int) (miss : x ≠ key) :
      Shift key F (i,x::xs) (Method.padded (F i) paid)
        (Method.padded (F i) (paid+3)) (i+1,xs) (Method.padded (F (i+1)) (paid+3+1))

def search (w : Window D) (m : Memory) (F : Nat → Memory) : Plan View View where
  valid a u := u.blocks.size + (4*a.2.length+3) ≤ 2^31
  footprint := live w m F
  rank a := a.2.length
  slots a := tests w.key a.2
  value := answer w.key
  tested := Tested .object w.key
  move := Shift w.key F

def release (w : Window D) (m : Memory) (F : Nat → Memory) (a : View) (out : Memory) :=
  ∃ count, out = Method.padded (F a.1) count ∧
    ∀ k vs, To library (.live (.leave :: k) vs out)
      (.live k vs (Method.padded (params w locs m) (Mode.width .object + count)))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

set_option theseus.traceVC true in
theorem scan (ops : Operations library w locs .object m F)
    (data : Suffix w m w.first xs)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal library site.statement (F w.first) k vs
      (answer w.key (w.first,xs)) (tests w.key xs) (fun a _ => Suffix w m a.1 a.2)
      (release w m F) := by
  fail_if_success cpp_vc_while earlier using (search w m F) (w.first,xs)
  fail_if_success cpp_vc_while raw using (search w m F) (w.first,xs)
  cpp_vc_step [site, search w m F, (w.first,xs)]
  cpp_report
  fail_if_success cpp_replay "while.absent" => rfl
  fail_if_success (cpp_replay "while.initialValue" => rfl); done
  cpp_vc_auto
  cpp_replay "while.initiation" =>
    change (F w.first).blocks.size + (4*xs.length+3) ≤ 2^31
    rw [ops.size,Nat.add_assoc]
    exact space
  cpp_replay "while.footprint" => exact ⟨data,0,rfl⟩
  cpp_replay "while.room" =>
    rw [ops.size,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tests_bound w.key xs) _) _) space
  cpp_replay "while.guard" =>
    intro a u h
    exact ops.inspect a u ⟨h.owns,h.holds⟩
  cpp_replay "while.body" =>
    intro a u v h
    obtain ⟨⟨room,own,_⟩,test⟩ := h
    change Tested .object w.key a u true v at test
    cases test with
    | advance i m' x xs miss =>
      obtain ⟨suffix,paid,rfl⟩ := own
      change Suffix w m i (x::xs) at suffix
      simp only [search,List.length_cons,Method.padded_size] at room
      rw [Method.padded_add]
      obtain ⟨_,path⟩ := ops.increment i (paid+3) suffix.more (by
        simp only [Method.padded_size,Mode.extra]
        omega)
      exact ⟨_,_,Guard.inBlock path,Shift.skip i paid x xs miss⟩
  cpp_replay "while.preservation" =>
    intro a u v b z h
    obtain ⟨⟨⟨room,_,_⟩,_⟩,step⟩ := h
    change Shift w.key F a u v b z at step
    cases step
    simp only [search,List.length_cons,Method.padded_size,ops.size] at room ⊢
    omega
  cpp_replay "while.frame" =>
    intro a u v b z h
    obtain ⟨⟨⟨_,own,_⟩,_⟩,step⟩ := h
    change Shift w.key F a u v b z at step
    cases step
    exact ⟨own.1.advance,_,rfl⟩
  cpp_replay "while.progress" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step
    exact Nat.lt_succ_self _
  cpp_replay "while.result" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step with
    | skip _ _ _ _ miss =>
      simp only [search,answer,seek,miss,↓reduceIte,List.drop_succ_cons,Prod.mk.injEq,and_true]
      omega
  cpp_replay "while.cost" =>
    intro a u v b z h
    have step : Shift w.key F a u v b z := h.change
    cases step with
    | skip _ _ _ _ miss =>
      simp only [search,Method.padded_size,ops.size,tests,miss,↓reduceIte]
      omega
  cpp_replay "while.exit" =>
    intro a u v h
    exact (stop (mode := .object) (m := m) (w := w) (F := F) a u v ⟨h.owns,h.holds⟩ h.checked).1.1
  cpp_replay "while.cleanup" =>
    intro a u v h
    obtain ⟨count,rfl⟩ := (stop (mode := .object) (m := m) (w := w) (F := F) a u v ⟨h.owns,h.holds⟩ h.checked).1.2
    exact ⟨count,rfl,ops.leave _ _⟩
  cpp_replay "while.finalCost" =>
    intro a u v h
    exact (stop (mode := .object) (m := m) (w := w) (F := F) a u v ⟨h.owns,h.holds⟩ h.checked).2

end WhileSearch
