import ProtocolCommits

/-! The commit projection forgets two kinds of unfinished business.
    One three-way tag per worker recovers the exact live record at any
    legal cut. The original event word is still needed to identify a path. -/
namespace Theseus.Framework.Protocol.Commits
open Library.Concurrent

inductive Stage where
  | free | calling | owing
  deriving DecidableEq

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {s u : Boundary O A X} {h : Log O A} {x : X}

def stage (w : Worker O A) : Stage :=
  match w.pc with
  | .idle => .free
  | .wait _ => .calling
  | .reply _ => .owing

abbrev Entries (O A : Type) := Nat → Option (Entry O A)

/-- Use the next script item for a call. For an outstanding reply,
    undo the implicit return of the last committed record. -/
def restore (w : Worker O A) (f : Entries O A) :
    Stage → Option (Worker O A × Entries O A)
  | .free => some (w,f)
  | .calling => do
    let o :: os := w.todo | none
    return (⟨os,w.seq,w.last,.wait o⟩,
      fun j => if j = w.seq then some (.called o w.last) else f j)
  | .owing => do
    let n+1 := w.seq | none
    let some (.saved o old a z true) := f n | none
    return (⟨w.todo,n,z,.reply a⟩,
      fun j => if j = n then some (.saved o old a z false) else f j)

theorem localExact {w : Worker O A} {f : Entries O A} (ok : Tracks w f) :
    restore (cursor w) (fun i => saved (f i)) (stage w) = some (w,f) := by
  have elsewhere (i : Nat) (ne : i ≠ w.seq) : saved (f i) = f i := by
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · obtain ⟨_,_,_,_,eq⟩ := ok.past i lt
      rw [eq]
      rfl
    rw [ok.future i gt]
    rfl
  have atKey := ok.current
  obtain ⟨os,n,z,pc⟩ := w
  cases pc with
  | idle =>
    change f n = none at atKey
    change some (_,fun i => saved (f i)) = some _
    congr 2
    funext i
    by_cases same : i = n
    · rw [same,atKey]; rfl
    exact elsewhere i same
  | wait o =>
    change f n = some (.called o z) at atKey
    change some (Worker.mk os n z (.wait o),
      fun i => if i = n then some (.called o z) else saved (f i)) =
      some (Worker.mk os n z (.wait o),f)
    congr 2
    funext i
    by_cases same : i = n
    · simp [same,atKey]
    rw [ite_eq_right same]
    exact elsewhere i same
  | reply a =>
    change ∃ op old, f n = some (.saved op old a z false) at atKey
    obtain ⟨op,old,eq⟩ := atKey
    simp only [stage,cursor,Worker.resume,restore,eq,saved,pure]
    congr 2
    funext i
    by_cases same : i = n
    · simp [same,eq]
    rw [ite_eq_right same]
    exact elsewhere i same

def recover (v : Summary O A X) (phase : Bool → Stage) : Option (Summary O A X) := do
  let left ← restore (v.workers false) (v.index false) (phase false)
  let right ← restore (v.workers true) (v.index true) (phase true)
  return ⟨fun t => if t then right.1 else left.1,v.current,
    fun t => if t then right.2 else left.2⟩

theorem recover_view (ok : Correct s) :
    recover (view s) (fun t => stage (s.workers t)) = some (output s) := by
  unfold recover view output
  simp only [localExact (ok false),localExact (ok true),Option.bind_eq_bind,Option.bind,
    pure]
  congr 2 <;> funext t <;> cases t <;> rfl

theorem liveStep (ok : Correct s) (ext : Extension d s h u) :
    (run d (view s) (ids h)).bind (fun v => recover v (fun t => stage (u.workers t))) =
    some (output u) := by
  rw [project ok ext]
  exact recover_view (ext.tracks ok)

def observe (c : Source O A) (d : Model O A X) (ts : List Bool) (phase : Bool → Stage) :=
  (read c d ts).bind fun v => recover v phase

theorem live (trace : Trace c d ws h x) :
    observe c d (ids h) (fun t => stage (ws t)) = some (output (replay c d h)) := by
  rw [← (agree trace).workers]
  exact liveStep initial (agree trace).run

theorem live_agreement {ws' : Workers O A} {g : Log O A} {y : X}
    (first : Trace c d ws h x) (second : Trace c d ws' g y)
    (bits : ids h = ids g) (atCut : ∀ t, stage (ws t) = stage (ws' t)) :
    output (replay c d h) = output (replay c d g) := by
  have one := live first
  have same : (fun t => stage (ws t)) = fun t => stage (ws' t) := funext atCut
  rw [bits,same] at one
  exact Option.some.inj (one.symm.trans (live second))

#print axioms localExact
#print axioms recover_view
#print axioms liveStep
#print axioms live
#print axioms live_agreement
end Theseus.Framework.Protocol.Commits
