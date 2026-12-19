import Theseus.Library.Mini.PlanAPI
import Theseus.Library.Mini.PlanView
import Theseus.Library.Mini.PlanCall

namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

theorem charge_rule {p : Program} (link : Header.Linked library p) (c : Charge) :
    Charge.Call p concretePlan c := by
  intro γ m q b k vs live ok dispatch room failure i order stack hd
  have own : concretePlan.own = budget := rfl
  rw [own]
  refine Rule.inspect (budget.read (b := b) (q := q) (m := m) live) ?_
  intro h
  by_cases zero : b.left c = 0
  · obtain ⟨space,safe⟩ := failure zero
    let mid := Method.padded m 1
    let out := Dynamic.install mid (Dynamic.Rollback.errorBlock c.code)
    have preserved : PlanAt mid q b := h.padded
    have after : PlanAt out q b := by
      refine preserved.transport ?_ h.layout.direct.runtime
      intro j _ lt
      simp [out,Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt]
    refine Rule.lift (out := out) (exit := .raised (Catch.object (m.blocks.size+1)))
      (word := []) (c.exception link h zero hd dispatch space safe) ?_
    unfold Charge.post
    rw [ite_eq_left zero,own]
    iintro ⟨W,B⟩
    imod budget.exchange h preserved (fun _ _ lt => Object.holes_at lt 1) $$ [$W $B] with ⟨W,B⟩
    have size : mid.blocks.size = m.blocks.size+1 := Method.padded_size
    have issue := Catch.issue (γ := γ) (x := c.code) (m := mid) (by omega) preserved.layout.direct.runtime
    rw [size] at issue
    imod issue $$ W with ⟨W,E⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,after.layout⟩
  · obtain ⟨written,changes⟩ := c.update h
    let out := Method.padded (c.updated m q b) 1
    have after : PlanAt out q (b.spend c) := written.padded
    have result : Changes m out 1 q.owns := changes.trans (Changes.holes _ 1 _)
    refine Rule.lift (out := out) (exit := .value .unit) (word := [])
      (c.success link h ok zero hd dispatch room) ?_
    unfold Charge.post
    rw [ite_eq_right zero,own]
    iintro ⟨W,B⟩
    imod budget.exchange h after (fun j no lt => result.same j lt no) $$ [$W $B] with ⟨W,B⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,after.layout,result⟩

end Theseus.Library.Mini
