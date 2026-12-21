import TemplateFacts
import RecurrenceCall

/-! Parameterize the physical obligations of PropagationChecksum by the numeric
    relation and its checked interface. Both routes use the same local effects. -/
namespace Theseus.Tests.Templates.Checksum
open Framework Framework.VC Framework.Propagation Logic Logic.Indexed
open Library Library.IntList RecurrenceSource RecurrenceCases RecurrenceChecksum PropagationCases

variable {m u v w : Memory} {s : Site} {all : List Node} {e : Env all} {a b : Index}
  {k : Code} {vs : Stack} {arm : Facts .checksum}

def view (all : List Node) (a : Index) (m u : Memory) : Point :=
  ⟨all.length,a.value.x.toNat,a.done.length,u.blocks.size-m.blocks.size⟩

structure Valid (arm : Facts .checksum) (all : List Node) (a : Index) (m u : Memory) : Prop where
  low : 0 ≤ a.value.x
  linear : arm.valid (view all a m u)
  identity : a.todo.reverse ++ a.done = all.reverse
  sum : 2*a.value.y = (a.done.length : Int)*(a.done.length+1)

/-- Frame an existential number of retired slots. Its exact value at
the end is a consequence of the inferred invariant. -/
def propagated (arm : Facts .checksum) (e : Env all) (m : Memory) : Plan Index Int :=
  {plan e m with
    valid := fun a u => Valid arm all a m u
    rank := fun a => all.length-a.value.x.toNat
    footprint := fun a u => At e a u ∧ ∃ paid, Changes m u paid e.writes}

theorem recover (h : Valid arm all a m u) : Balance all a := by
  have x : a.value.x.toNat = 1*a.done.length :=
    (arm.read h.linear).stride
  have low := h.low
  have sum := h.sum
  refine ⟨h.identity,⟨?_,?_⟩⟩
  · change a.value.x = 0 + 1*a.done.length; omega
  · change 2*(a.value.y-0) = 2*(a.done.length:Int)*(1*0+1) +
      1*1*a.done.length*((a.done.length:Int)-1)
    grind

theorem advance (h : (propagated arm e m).Advanced a u v b w) :
    Valid arm all b m w ∧ rank (view all b m w) < rank (view all a m u) := by
  have before := recover h.holds
  have shift := h.change.1
  have after := before.preserve shift
  have low : 0 ≤ a.value.x := h.holds.low
  have eq : b.value.x = a.value.x + 1 := by cases shift; rfl
  have len : b.done.length = a.done.length + 1 := by cases shift; rfl
  have more : 0 < a.todo.length := by cases shift; exact Nat.zero_lt_succ _
  have go : Propagation.allowed (profile .checksum) (view all a m u) .back := by
    have sum := before.split
    have x := (checksumFormula before.count).1
    change a.value.x.toNat < all.length
    omega
  have link : move (profile .checksum) (view all a m u) = view all b m w := by
    obtain ⟨paid,effect⟩ := h.owns.2
    have size := effect.size
    have cost := h.change.2.2.size
    change Point.mk all.length (a.value.x.toNat+1) (a.done.length+1) (u.blocks.size-m.blocks.size+1) =
      Point.mk all.length b.value.x.toNat b.done.length (w.blocks.size-m.blocks.size)
    rw [len,show a.value.x.toNat+1 = b.value.x.toNat by omega,
      show u.blocks.size-m.blocks.size+1 = w.blocks.size-m.blocks.size by omega]
  have step := arm.step h.holds.linear go
  rw [link] at step
  exact ⟨⟨by omega,step.1,after.identity,(checksumFormula after.count).2⟩,step.2⟩

theorem retirement (h : (propagated arm e m).Live a u) (empty : a.todo = []) :
    Changes m u all.length e.writes := by
  have len : a.done.length = all.length := by simpa [empty] using (recover h.holds).split
  have paid : u.blocks.size-m.blocks.size = 1*a.done.length :=
    (arm.read h.holds.linear).slots
  obtain ⟨slots,effect⟩ := h.owns.2
  have size := effect.size
  rw [show all.length = slots by omega]
  exact effect

theorem traverse (arm : Facts .checksum) (state : At e (RecurrenceChecksum.start all) m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + all.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal program checksumSite.statement m k vs (answer all) all.length
      (fun y out => At e (finalState all y) out)
      (fun _ out => Changes m out all.length e.writes) := by
  have origin : view all (RecurrenceChecksum.start all) m m = Propagation.start all.length := by
    unfold view
    rw [Nat.sub_self]
    rfl
  refine Plan.run (test := checksum.guard) (step := .block statements)
    checksumSite (propagated arm e m) (RecurrenceChecksum.start all) updated.replay phase
    ⟨Int.le_refl _,by rw [origin]; exact arm.init _,
      List.append_nil _,rfl⟩
    ⟨state,0,Changes.refl _ _⟩ rfl (cost _) room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u h
    exact ⟨_,_,⟨rfl,rfl⟩,guard h.owns.1⟩
  · rintro ⟨_|⟨x,xs⟩,ys,value⟩ u v h
    · have no := h.checked.1
      contradiction
    obtain ⟨_,eq⟩ := h.checked
    subst v
    have space : u.blocks.size + (0+1+slots xs) ≤ 2^31 := h.room
    obtain ⟨w,run,current,changed⟩ := body h.owns.1 (recover h.holds) bound (by omega)
    exact ⟨_,w,run,.next,current,changed⟩
  · intro _ _ _ _ _ h
    exact (advance h).1
  · intro a u v b w h
    obtain ⟨_,effect⟩ := h.owns.2
    exact ⟨h.change.2.1,_,effect.trans h.change.2.2⟩
  · intro _ _ _ _ _ h
    exact (advance h).2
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
    have empty : a.todo = [] := by simpa using stop
    obtain ⟨done,value,_⟩ := (recover h.holds).finish empty
    have final : a = finalState all (answer all) := by
      unfold finalState
      rw [← done,← value,← empty]
    exact final ▸ h.owns.1
  · intro a u v h
    obtain ⟨stop,eq⟩ := h.checked
    subst v
    exact retirement h.toLive (by simpa using stop)
  · intro a u v h
    obtain ⟨stop,eq⟩ := h.checked
    subst v
    have empty : a.todo = [] := by simpa using stop
    change u.blocks.size = u.blocks.size + slots a.todo
    rw [empty]; rfl

open Library RecurrenceActivation

theorem call (arm : Facts .checksum) {i : Info} {args : Stack} {order : List Nat} (h : Ready m s all) (null : Guarded m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.loc s.field],vs)) :
    ∃ out, Ready out s all.reverse ∧ Changes m out (3+all.length) (footprint s all) ∧
      To program (.live (.invoke i checksumDecl.key order :: k) args m)
        (.live k (.num (answer all) :: vs) out) := by
  let a := callBase m s
  let rest := (suffix.drop 1).map Instr.exec ++ tail checksumDecl.key k
  have ordinary : Object.Ordinary rest := phase
  have entry := prepare (k := k) (i := i) h null (by omega) given
  obtain ⟨mid,last,step,_,_,path⟩ := traverse (vs := vs) arm (setup h null) bound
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

def Goal : Prop := ∀ {m : Memory} {s : Site} {all : List Node} {k : Code} {vs : Stack}
    (γ : GName) (_live : concrete.live m s all)
    (_bound : all.length ≤ 65535) (_room : m.blocks.size + (3+all.length) ≤ 2^31)
    (_phase : Object.Ordinary k),
    Invocation γ program checksumDecl.key [.loc s.field] m (representation γ s all) k vs
      (post γ m s all)

theorem invocation (arm : Facts .checksum) : Goal := by
  intro m s all k vs γ live bound room phase
  intro i order stack given
  apply Rule.inspect (representation.ready live.1)
  intro h
  obtain ⟨out,ready,changed,path⟩ := call (i := i) arm h live.2.1 bound room phase given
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

theorem template : Goal := invocation (direct _)
theorem automatic (mode : Propagation.Method) : Goal := invocation (inferred _ mode)

#print axioms template
#print axioms automatic
end Theseus.Tests.Templates.Checksum
