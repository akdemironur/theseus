import RecurrencePhysical

/-! The exact selected loop followed by the imported publication and
return. The entry and result are inside the activation. Local setup
and destruction of that activation are outside this statement. -/
namespace Theseus.Tests.RecurrenceChecksum
open Framework Framework.VC Framework.Recurrence Logic Logic.Indexed Library Library.IntList
open RecurrenceCases RecurrenceSource

variable {m : Memory} {all : List Node} {e : Env all} {k : Code} {vs : Stack}

def plan (e : Env all) (entry : Memory) : Plan Index Int where
  valid a _ := Balance all a
  footprint a m := At e a m ∧ Changes entry m a.done.length e.writes
  rank a := a.todo.length
  slots a := slots a.todo
  value _ := answer all
  tested a m flag v := (!a.todo.isEmpty) = flag ∧ v = m
  move a m _ b w := Move a b ∧ At e b w ∧ Changes m w 1 e.writes

def finalState (all : List Node) (y : Int) : Index := ⟨[],all.reverse,⟨all.length,y⟩⟩

theorem traverse (state : At e (start all) m) (bound : all.length ≤ 65535)
    (room : m.blocks.size + all.length ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program checksumSite.statement m k vs (answer all) all.length
      (fun y out => At e (finalState all y) out)
      (fun _ out => Changes m out all.length e.writes) := by
  refine Plan.run (test := checksum.guard) (step := .block statements)
    checksumSite (plan e m) (start all) updated.replay phase (initial all)
    ⟨state,Changes.refl _ _⟩ rfl (cost _) room ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl)
    ?_ ?_ ?_ ?_
  · intro a u h
    exact ⟨_,_,⟨rfl,rfl⟩,guard h.owns.1⟩
  · intro a u v h
    obtain ⟨yes,eqTest⟩ := h.checked
    subst v
    obtain ⟨b,step,_,_,paid,_⟩ := Balance.extend h.holds yes bound
    have space : u.blocks.size + slots a.todo ≤ 2^31 := h.room
    have lt : u.blocks.size < 2^31 := by omega
    cases step
    obtain ⟨w,run,current,changed⟩ := body h.owns.1 h.holds bound lt
    exact ⟨_,w,run,.next,current,changed⟩
  · intro a u v b w h
    exact Balance.preserve h.holds h.change.1
  · intro a u v b w h
    obtain ⟨step,current,changed⟩ := h.change
    cases step
    exact ⟨current,h.owns.2.trans changed⟩
  · intro a u v b w h
    cases h.change.1
    exact Nat.lt_succ_self _
  · intro a u v b w h
    obtain ⟨step,_,changed⟩ := h.change
    cases step with
    | @next x xs ys value =>
      change w.blocks.size + slots xs = u.blocks.size + slots (x::xs)
      rw [changed.size,slots]
      omega
  · intro a u v h
    obtain ⟨stop,eqTest⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    obtain ⟨done,value,_⟩ := Balance.finish h.holds empty
    have final : a = finalState all (answer all) := by
      unfold finalState
      rw [← done,← value,← empty]
    exact final ▸ h.owns.1
  · intro a u v h
    obtain ⟨stop,eqTest⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    have eq : a.done.length = all.length := by simpa [empty] using Balance.split h.holds
    rw [← eq]
    exact h.owns.2
  · intro a u v h
    obtain ⟨stop,eqTest⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    change u.blocks.size = u.blocks.size + slots a.todo
    rw [(Balance.finish h.holds empty).2.2,Nat.add_zero]

/-- All statements from the selected loop through the function's
return expression. No hand-encoded pointer assignment or result AST. -/
def suffix := checksumSite.statements.drop checksumSite.index

theorem run (state : At e (start all) m) (bound : all.length ≤ 65535)
    (room : m.blocks.size + all.length ≤ 2^31) (phase : Object.Ordinary k) :
    ∃ out, Ready out e.site all.reverse ∧ Changes m out all.length e.writes ∧
      out.blocks.size ≤ 2^31 ∧ e.vars.Live checksum.pair ⟨all.length,answer all⟩ out ∧
      To program (.live (suffix.map Instr.exec ++ k) vs m)
        (.live (.jump .ret :: k) (.num (answer all) :: vs) out) := by
  let rest := (suffix.drop 1).map Instr.exec ++ k
  have ordinary : Object.Ordinary rest := phase
  obtain ⟨mid,endState,changed,_,space,path⟩ := traverse (vs := vs) state bound room ordinary
  have turn : Turn mid e.site [] all.reverse := endState.turn
  have publishEffect : Changes mid (publish mid e.site all.reverse) 0 (footprint e.site all) :=
    Changes.write turn.pending.field _ (.inl e.site.ownsField)
  have last := keepSlots endState.locals publishEffect e.varsOutside
  obtain ⟨b,slot⟩ := endState.saved
  obtain ⟨c,result⟩ := last.y
  refine ⟨_,turn.finish,changed.trans (publishEffect.widen (fun _ hit => .inl hit)),
    by rw [publishEffect.size]; exact space,last,path.trans ?_⟩
  refine (Exec.discard (eval_assign (eval_read (Eval.var endState.prev) slot (by intro eq; cases eq))
    (Eval.var endState.head) turn.pending.field) _ _).trans ?_
  exact Arguments.ret (eval_read (Eval.var last.sum) result (by intro eq; cases eq))

#print axioms traverse
#print axioms run
end Theseus.Tests.RecurrenceChecksum
