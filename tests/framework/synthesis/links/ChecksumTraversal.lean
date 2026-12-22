import ChecksumLinked
import TemplateChecksum

/-! Parametric form of the entry/suffix proofs in RecurrenceCall and
TemplateChecksum. The occurrence is transported across both header links.
Reuse the same balance, rank, guard and continuation obligations. -/
namespace Theseus.Tests.SumProof
open Framework Framework.VC Framework.Propagation Logic Logic.Indexed
open Library Library.IntList RecurrenceCases RecurrenceChecksum PropagationCases
open Templates Templates.Checksum

variable {p : Program} {m : Memory} {s : Site} {all : List Node} {e : Env all}
  {k : Code} {vs : Stack}

section
open RecurrenceActivation
variable {i : Info} {order : List Nat} {args : Stack}

theorem enter (link : Header.Linked RecurrenceSource.program p) (h : Ready m s all) (null : Guarded m)
    (room : m.blocks.size + 3 ≤ 2^31) (given : gather order args = ([.loc s.field],vs)) :
    To p (.live (.invoke i checksumDecl.key order :: k) args m)
      (.live (suffix.map Instr.exec ++ tail checksumDecl.key k) vs ((callBase m s).entry m)) := by
  let a := callBase m s
  have bind : bindParam m.enter ⟨"d14",ptrTy,true⟩ (.loc s.field) =
      .ok (bindRef m "d14" s.field) := by
    have elem : m.enter.element s.field = .ok _ := h.field.element
    simp [bindParam,Memory.bind,elem,Bind.bind,Except.bind]
    rfl
  have found : p.funcs.find? (·.name == checksumDecl.key) =
      some ⟨checksumDecl.key,[⟨"d14",ptrTy,true⟩],.int,.block checksumSite.statements,true⟩ :=
    link.function checksumDecl.found
  refine (RecurrenceActivation.invoke found (by decide) rfl h.runtime bind given).trans ?_
  have first : Exec p (checksumSite.statements[0]'(by decide))
      (bindRef m "d14" s.field).enter (a.firstSite m).before := by
    apply PointerLocal.declare (m := bindRef m "d14" s.field) (id := "d15") (a := .null) (t := nodeTy)
      (by change m.blocks.size < 2^31; omega) null.nz
    exact Eval.cast Eval.lit (by decide) rfl
  let more := suffix.map Instr.exec ++ tail checksumDecl.key k
  let pos := "tests/framework/synthesis/Recurrence.hpp:16:15"
  let pos' := "tests/framework/synthesis/Recurrence.hpp:17:13"
  exact (first _ _).trans (Base.setup (a := a) room pos pos' more vs)


end

theorem walk (link : Header.Linked RecurrenceSource.program p) (arm : Facts .checksum) (state : At e (RecurrenceChecksum.start all) m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + all.length ≤ 2^31)
    (phase : Object.Ordinary k) :
    Traversal p checksumSite.statement m k vs (answer all) all.length
      (fun y out => At e (finalState all y) out)
      (fun _ out => Changes m out all.length e.writes) := by
  have origin : view all (RecurrenceChecksum.start all) m m = Propagation.start all.length := by
    unfold view
    rw [Nat.sub_self]
    rfl
  refine Plan.run (test := checksum.guard) (step := .block statements)
    (checksumSite.link link) (propagated arm e m) (RecurrenceChecksum.start all) updated.replay phase
    ⟨Int.le_refl _,by rw [origin]; exact arm.init _,
      List.append_nil _,rfl⟩
    ⟨state,0,Changes.refl _ _⟩ rfl (cost _) room
    ?_ ?_ ?_ ?_ ?_ (fun _ _ _ _ _ _ => rfl) ?_ ?_ ?_ ?_
  · intro a u h
    exact ⟨_,_,⟨rfl,rfl⟩,SumSteps.checkGuard h.owns.1⟩
  · rintro ⟨_|⟨x,xs⟩,ys,value⟩ u v h
    · have no := h.checked.1
      contradiction
    obtain ⟨_,eq⟩ := h.checked
    subst v
    have space : u.blocks.size + (0+1+slots xs) ≤ 2^31 := h.room
    obtain ⟨w,run,current,changed⟩ := SumSteps.iteration (p:=p) h.owns.1 (recover h.holds) bound (by omega)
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

theorem execute (link : Header.Linked RecurrenceSource.program p) (arm : Facts .checksum) {i : Info} {args : Stack} {order : List Nat} (h : Ready m s all) (null : Guarded m)
    (bound : all.length ≤ 65535) (room : m.blocks.size + (3+all.length) ≤ 2^31)
    (phase : Object.Ordinary k) (given : gather order args = ([.loc s.field],vs)) :
    ∃ out, Ready out s all.reverse ∧ Changes m out (3+all.length) (footprint s all) ∧
      To p (.live (.invoke i checksumDecl.key order :: k) args m)
        (.live k (.num (answer all) :: vs) out) := by
  let a := callBase m s
  let rest := (suffix.drop 1).map Instr.exec ++ tail checksumDecl.key k
  have ordinary : Object.Ordinary rest := phase
  have entry := enter link (k := k) (i := i) h null (by omega) given
  obtain ⟨mid,last,step,_,_,path⟩ := walk link (vs := vs) arm (setup h null) bound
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


end Theseus.Tests.SumProof
