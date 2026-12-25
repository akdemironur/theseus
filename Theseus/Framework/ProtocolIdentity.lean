import Theseus.Framework.ProtocolReplay

/-! Recover exact pending records and the immutable earlier calls.
    A returned key has advanced out of the worker's available range. -/
namespace Theseus.Framework.Protocol
open Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {op : O} {os : List O} {a : A} {old z : Int}
  {t : Bool} {i : Nat} {x : X} {h : Log O A} {s u : Boundary O A X}
  {e : Event O A}

structure Tracks (w : Worker O A) (f : Nat → Option (Entry O A)) : Prop where
  future : ∀ i, w.seq < i → f i = none
  current : match w.pc with
    | .idle => f w.seq = none
    | .wait op => f w.seq = some (.called op w.last)
    | .reply answer => ∃ op old, f w.seq = some (.saved op old answer w.last false)
  past : ∀ i, i < w.seq → ∃ op old a z, f i = some (.saved op old a z true)

def Correct (s : Boundary O A X) := ∀ t, Tracks (s.workers t) (s.index t)

theorem initial : Correct (start c d) :=
  fun _ => ⟨fun _ _ => rfl,rfl,fun i lt => False.elim (Nat.not_lt_zero i lt)⟩

private theorem put_other {w : Bool} (f : Index O A) (j : Nat) (v : Option (Entry O A))
    (different : t ≠ w) : put f t j v w = f w := by
  funext i
  simp [put,different]

theorem Correct.step (ok : Correct s) (event : Allows d s e) : Correct (advance d s e) := by
  intro w
  have track := ok w
  cases event with
  | @call t o rest idle todo =>
    by_cases same : t = w
    · subst w
      simp only [advance,update_self,Worker.invoke]
      refine ⟨fun i gt => ?_,by simp [put],fun i lt => ?_⟩
      · simpa [put,Nat.ne_of_gt gt] using track.future i gt
      · simpa [put,Nat.ne_of_lt lt] using track.past i lt
    · simpa [advance,update_other _ _ (Ne.symm same),put_other _ _ _ same] using track
  | @commit t o answer saved next waiting effect =>
    by_cases same : t = w
    · subst w
      simp only [advance,waiting,effect,update_self,Worker.save]
      refine ⟨fun i gt => ?_,⟨o,(s.workers t).last,by simp [put]⟩,fun i lt => ?_⟩
      · simpa [put,Nat.ne_of_gt gt] using track.future i gt
      · simpa [put,Nat.ne_of_lt lt] using track.past i lt
    · simpa [advance,waiting,update_other _ _ (Ne.symm same),put_other _ _ _ same] using track
  | @ret t a ready =>
    by_cases same : t = w
    · subst w
      have prior := track.current
      rw [ready] at prior
      obtain ⟨o,old,found⟩ := prior
      simp only [advance,update_self,Worker.resume]
      refine ⟨fun i gt => ?_,?_,fun i lt => ?_⟩
      · change (s.workers t).seq + 1 < i at gt
        have more : (s.workers t).seq < i := by omega
        simpa [put,Nat.ne_of_gt more] using track.future i more
      · simp [put,track.future _ (Nat.lt_succ_self _)]
      · change i < (s.workers t).seq + 1 at lt
        by_cases now : i = (s.workers t).seq
        · subst i
          exact ⟨o,old,a,(s.workers t).last,by simp [put,found,Entry.close]⟩
        · simpa [put,now] using track.past i (by omega)
    · simpa [advance,update_other _ _ (Ne.symm same),put_other _ _ _ same] using track

theorem Extension.tracks (ok : Extension d s h u) (first : Correct s) : Correct u := by
  induction ok with
  | empty => exact first
  | snoc _ event ih => exact ih.step event

theorem track (trace : Trace c d ws h x) : Correct (replay c d h) :=
  (agree trace).run.tracks initial


/-- Publication records a past operation, its matching answer and the
    exact output saved at that instant. It makes no assertion that
    subsequent operations preserve the same payload. -/
inductive Grows : Option (Entry O A) → Option (Entry O A) → Prop
  | same (v) : Grows v v
  | new (v) : Grows none v
  | publish (o : O) (j : Int) (b : A) (y : Int) (done : Bool) :
      Grows (some (.called o j)) (some (.saved o j b y done))
  | close (o : O) (j : Int) (b : A) (y : Int) :
      Grows (some (.saved o j b y false)) (some (.saved o j b y true))

theorem Grows.trans {r s t : Option (Entry O A)} (first : Grows r s) (next : Grows s t) :
    Grows r t := by
  cases first with
  | same => exact next
  | new => exact .new _
  | publish => cases next <;> exact .publish ..
  | close => cases next; exact .close ..

theorem Grows.saved {r : Option (Entry O A)} {done : Bool}
    (ok : Grows (some (.saved op old a z done)) r) :
    ∃ final, r = some (.saved op old a z final) ∧ (done → final) := by
  cases ok with
  | same => exact ⟨_,rfl,id⟩
  | close => exact ⟨_,rfl,fun _ => rfl⟩

private theorem Grows.update {f : Index O A} {j : Nat} {v : Option (Entry O A)}
    (step : Grows (f t j) v) (w : Bool) (i : Nat) : Grows (f w i) (put f t j v w i) := by
  unfold put
  split
  · rename_i same
    obtain ⟨rfl,rfl⟩ := same
    exact step
  · exact .same _

theorem Correct.grows (ok : Correct s) (event : Allows d s e) (w : Bool) (i : Nat) :
    Grows (s.index w i) ((advance d s e).index w i) := by
  cases event with
  | @call t o rest idle todo =>
    have prior := (ok t).current
    rw [idle] at prior
    apply Grows.update
    rw [show s.index _ _ = none from prior]
    exact .new _
  | @commit t o b value next waiting effect =>
    have prior := (ok t).current
    rw [waiting] at prior
    simp only [advance,waiting]
    apply Grows.update
    rw [show s.index _ _ = some (.called _ _) from prior]
    exact .publish ..
  | @ret t b ready =>
    have prior := (ok t).current
    rw [ready] at prior
    obtain ⟨o,j,found⟩ := prior
    apply Grows.update
    rw [found]
    exact .close ..

theorem Extension.grows (run : Extension d s h u) (ok : Correct s) (t : Bool) (i : Nat) :
    Grows (s.index t i) (u.index t i) := by
  induction run with
  | empty => exact .same _
  | snoc prefixRun step ih => exact ih.trans ((prefixRun.tracks ok).grows step _ _)

theorem prefixLaw {suffix : Log O A} (trace : Trace c d ws (h ++ suffix) x) :
    let cut := replay c d h
    let out := replay c d (h ++ suffix)
    Trace c d cut.workers h cut.current ∧
    Extension d cut suffix out ∧
    ∀ t i, Grows (cut.index t i) (out.index t i) := by
  obtain ⟨mid,before,after⟩ := (agree trace).run.split (head:=h) rfl
  have eq : replay c d h = mid := before.exact.1
  have valid := before.sound (c:=c) .empty
  rw [before.exact.2] at valid
  dsimp only
  rw [eq]
  exact ⟨valid,after,after.grows (before.tracks initial)⟩


def Transition (d : Model O A X) (s u : Boundary O A X) : Event O A → Prop
  | .call t i old op =>
      (s.workers t).seq = i ∧ (s.workers t).last = old ∧
      s.index t i = none ∧ u.index t i = some (.called op old) ∧ u.current = s.current
  | .commit t i a =>
      ∃ op old z, s.index t i = some (.called op old) ∧ old = (s.workers t).last ∧
        d.apply t op old s.current = ((a,z),u.current) ∧
        u.index t i = some (.saved op old a z false) ∧ (u.workers t).last = z
  | .ret t i a =>
      ∃ op old z, s.index t i = some (.saved op old a z false) ∧
        u.index t i = some (.saved op old a z true) ∧ (u.workers t).last = z ∧
        (u.workers t).seq = i+1 ∧ u.current = s.current

theorem records (ok : Correct s) (event : Allows d s e) :
    Transition d s (advance d s e) e := by
  cases event with
  | @call t o rest idle todo =>
    have prior := (ok t).current
    rw [idle] at prior
    exact ⟨rfl,rfl,prior,by simp [advance,put],rfl⟩
  | @commit t o b saved next waiting effect =>
    have prior := (ok t).current
    rw [waiting] at prior
    refine ⟨o,(s.workers t).last,saved,prior,rfl,?_,?_,?_⟩ <;>
      simp [advance,waiting,effect,put,Worker.save]
  | @ret t b ready =>
    have prior := (ok t).current
    rw [ready] at prior
    obtain ⟨o,j,found⟩ := prior
    exact ⟨o,j,(s.workers t).last,found,by simp [advance,put,found,Entry.close],
      by simp [advance,Worker.resume],by simp [advance,Worker.resume],rfl⟩

private theorem Extension.single (run : Extension d s h u) (eq : h = [e]) (ok : Correct s) :
    Transition d s u e := by
  cases run with
  | empty => cases eq
  | @snoc head mid last prior next =>
    have len := congrArg List.length eq
    simp at len
    subst head
    cases eq
    have same : s = mid := prior.exact.1
    subst mid
    exact records ok next

theorem eventAt {tail : Log O A} (trace : Trace c d ws ((h ++ [e]) ++ tail) x) :
    Transition d (replay c d h) (replay c d (h ++ [e])) e := by
  obtain ⟨prefixRun,_,_⟩ := prefixLaw (h:=h ++ [e]) trace
  obtain ⟨_,more,_⟩ := prefixLaw (h:=h) (suffix:=[e]) prefixRun
  exact more.single rfl (track (prefixLaw (h:=h) (suffix:=[e]) prefixRun).1)

end Theseus.Framework.Protocol
