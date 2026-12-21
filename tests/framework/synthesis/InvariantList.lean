import InvariantCases
import RecurrenceCall

/-! Reuse the checked physical update under the newly derived identity,
arithmetic relation and rank. The entire continuation is replayed using
that traversal, including publication, retirement and ownership return. -/
namespace Theseus.Tests.InvariantList
open Framework Framework.VC Framework.Recurrence Framework.Invariant Logic Logic.Indexed
open RecurrenceSource RecurrenceCases InvariantCases RecurrenceChecksum
open Library Library.IntList

variable {m : Memory} {all : List Node} {e : Env all} {s : Site}
  {a b : Index} {k : Code} {vs : Stack}

def view (all : List Node) (a : Index) := chains all a.todo a.done a.value
def valid (all : List Node) (a : Index) := listProposal.Holds listTask (view all a)

def inferred (e : Env all) (m : Memory) : Plan Index Int :=
  {plan e m with valid := fun a _ => valid all a, rank := fun a => listProposal.measure (view all a)}

theorem facts (h : valid all a) :
    a.value.x = a.done.length ∧ 2*a.value.y = a.value.x*(a.value.x+1) ∧
    a.todo.length + a.done.length = all.length ∧ a.todo.reverse ++ a.done = all.reverse := by
  have ok := listReplay.laws.read h
  have x : a.value.x = 1 * a.done.length := ok.numeric.count
  have y : 2 * 1 * a.value.y = 1 * a.value.x * a.value.x + listC * a.value.x := ok.numeric.total
  rw [InvariantCases.picks.2.2.2.1] at y
  exact ⟨by omega,by grind,ok.shape⟩

theorem localRule (h : valid all a) : Balance all a := by
  obtain ⟨x,y,_,identity⟩ := facts h
  refine ⟨identity,⟨?_,?_⟩⟩
  · change a.value.x = 0 + 1*a.done.length; omega
  · change 2*(a.value.y-0) = 2*(a.done.length:Int)*(1*0+1) +
      1*1*a.done.length*((a.done.length:Int)-1)
    grind

theorem advance (h : valid all a) (step : Move a b) :
    valid all b ∧ listProposal.measure (view all b) < listProposal.measure (view all a) := by
  cases step
  exact listReplay.advance h (fun _ => ⟨rfl,rfl⟩) rfl

theorem finish (h : valid all a) (empty : a.todo = []) :
    a = finalState all (answer all) := by
  obtain ⟨x,y,size,identity⟩ := facts h
  have done : a.done = all.reverse := by simpa [empty] using identity
  have count : a.value.x = all.length := by simpa [done] using x
  have sum : a.value.y = answer all := by
    rw [count] at y
    dsimp only [answer]
    rw [← y]
    omega
  unfold finalState
  rw [← done,← empty,← count,← sum]

theorem traverse (state : At e (start all) m) (bound : all.length ≤ 65535)
    (room : m.blocks.size + all.length ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal program checksumSite.statement m k vs (answer all) all.length
      (fun y out => At e (finalState all y) out)
      (fun _ out => Changes m out all.length e.writes) := by
  refine Plan.run (test := checksum.guard) (step := .block statements)
    checksumSite (inferred e m) (start all) listReplay.bound.replay phase
    (listReplay.laws.start all.length all) ⟨state,Changes.refl _ _⟩ rfl (cost _) room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u h
    exact ⟨_,_,⟨rfl,rfl⟩,guard h.owns.1⟩
  · rintro ⟨_|⟨x,xs⟩,ys,value⟩ u v h
    · have no := h.checked.1
      contradiction
    obtain ⟨_,eq⟩ := h.checked
    subst v
    have space : u.blocks.size + (0+1+slots xs) ≤ 2^31 := h.room
    obtain ⟨w,run,current,changed⟩ := body h.owns.1 (localRule h.holds) bound (by omega)
    exact ⟨_,w,run,.next,current,changed⟩
  · intro a u v b w h
    exact (advance h.holds h.change.1).1
  · intro a u v b w h
    obtain ⟨step,current,changed⟩ := h.change
    cases step
    exact ⟨current,h.owns.2.trans changed⟩
  · intro a u v b w h
    exact (advance h.holds h.change.1).2
  · intro a u v b w h
    obtain ⟨step,_,changed⟩ := h.change
    cases step with
    | @next x xs ys value =>
      change w.blocks.size + slots xs = u.blocks.size + slots (x::xs)
      rw [changed.size,slots]
      omega
  · intro a u v h
    obtain ⟨stop,eq⟩ := h.checked
    subst v
    exact finish h.holds (by simpa using stop) ▸ h.owns.1
  · intro a u v h
    obtain ⟨stop,eq⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    have len : a.done.length = all.length := by simpa [empty] using (facts h.holds).2.2.1
    rw [← len]
    exact h.owns.2
  · intro a u v h
    obtain ⟨stop,eq⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    change u.blocks.size = u.blocks.size + slots a.todo
    rw [empty]; rfl

open RecurrenceActivation

theorem call {i : Info} {args : Stack} {order : List Nat} (h : Ready m s all) (null : Guarded m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.loc s.field],vs)) :
    ∃ out, Ready out s all.reverse ∧ Changes m out (3+all.length) (footprint s all) ∧
      To program (.live (.invoke i checksumDecl.key order :: k) args m)
        (.live k (.num (answer all) :: vs) out) := by
  let a := callBase m s
  let rest := (suffix.drop 1).map Instr.exec ++ tail checksumDecl.key k
  have ordinary : Object.Ordinary rest := phase
  have entry := prepare (k := k) (i := i) h null (by omega) given
  obtain ⟨mid,last,step,_,_,path⟩ := traverse (vs := vs) (setup h null) bound
    (by rw [Base.size]; omega) ordinary
  have turn : Turn mid s [] all.reverse := last.turn
  let out := publish mid s all.reverse
  have published : Changes mid out 0 (footprint s all) :=
    Changes.write turn.pending.field _ (.inl s.ownsField)
  have changed := step.trans (published.widen (fun _ hit => .inl hit))
  have effect : Changes m (RecurrenceActivation.done m out) (3+all.length) (footprint s all) := by
    refine RecurrenceActivation.frame changed ?_
    rintro j lt (hit|eq|localHit)
    · exact hit
    · exact False.elim (Nat.ne_of_lt lt eq)
    · exact False.elim (Nat.lt_asymm lt (a.lower m localHit))
  have after : Ready (RecurrenceActivation.done m out) s all.reverse := by
    refine turn.finish.transport ?_ (effect.runtime h.runtime)
    intro j owned
    exact RecurrenceActivation.prior (h.layout.owned (owned.imp_right inside_reverse.mp))
  have finalSlots := keepSlots last.locals published (activation h).varsOutside
  obtain ⟨b,prev⟩ := last.saved
  obtain ⟨c,sum⟩ := finalSlots.y
  refine ⟨_,after,effect,entry.trans (path.trans ?_)⟩
  refine (Exec.discard (eval_assign (eval_read (Eval.var last.prev) prev (by intro ne; cases ne))
    (Eval.var last.head) turn.pending.field) _ _).trans ?_
  exact (Arguments.ret (eval_read (Eval.var finalSlots.sum) sum (by intro ne; cases ne))).trans
    (close (RecurrenceChecksum.valid m s) changed)

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

/-- Use the original caller contract and postcondition for all inputs,
including those outside the elimination trace. -/
theorem invocation (γ : GName) (live : concrete.live m s all)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) :
    Invocation γ program checksumDecl.key [.loc s.field] m (representation γ s all) k vs
      (post γ m s all) := by
  intro i order stack given
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,ready,changed,path⟩ := call (i := i) h live.2.1 bound room phase given
  refine Rule.lift (out := out) (exit := .value (.num (answer all))) path ?_
  have swap := representation.exchange (γ := γ) h.layout ready
    (fun _ member => .inl (inside_reverse.mp member)) changed.same
  unfold RecurrenceChecksum.post
  iintro R
  imod swap $$ R with ⟨W,P⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,changed,ready.live (changed.dead _ live.2.1)⟩

end
#print axioms invocation
end Theseus.Tests.InvariantList
