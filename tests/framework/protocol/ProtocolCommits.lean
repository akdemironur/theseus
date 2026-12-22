import Theseus.Framework.ProtocolTotals

/-! Infer the committed facts from just the committing workers, in order.
This projection deliberately omits event order outside commits. It cannot
replace an exact replay boundary when a caller may still owe a reply. -/
namespace Theseus.Framework.Protocol.Commits
open Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X}
  {ws : Workers O A} {s u : Boundary O A X} {h : Log O A} {x : X}
  {t : Bool} {e : Event O A}

def who : Event O A → Option Bool
  | .commit t .. => some t
  | _ => none

def ids (h : Log O A) := h.filterMap who

/-- A cursor through the script of committed operations. A waiting
operation has not consumed a position. A saved answer already has. -/
def cursor (w : Worker O A) : Worker O A :=
  match w.pc with
  | .idle => w
  | .wait o => { w with pc := .idle, todo := o :: w.todo }
  | .reply _ => w.resume

def saved : Option (Entry O A) → Option (Entry O A)
  | some (.saved o old a z _) => some (.saved o old a z true)
  | _ => none

structure Summary (O A X : Type) where
  workers : Workers O A
  current : X
  index : Index O A

def view (s : Boundary O A X) : Summary O A X :=
  ⟨fun t => cursor (s.workers t),s.current,fun t j => saved (s.index t j)⟩

/-- Compute the next operation, sequence, old output, answer, new output
and state. The true flag closes this record in the serialized history only. -/
def step (d : Model O A X) (v : Summary O A X) (t : Bool) : Option (Summary O A X) :=
  let w := v.workers t
  match w.todo with
  | [] => none
  | o :: tail =>
    let ((a,z),y) := d.apply t o w.last v.current
    some ⟨update v.workers t ⟨tail,w.seq + 1,z,.idle⟩,y,
      put v.index t w.seq (some (.saved o w.last a z true))⟩

def run (d : Model O A X) (v : Summary O A X) (ts : List Bool) :=
  ts.foldl (fun out t => out.bind fun v => step d v t) (some v)

private theorem updateCursor (ws : Workers O A) (t : Bool) (w : Worker O A) :
    (fun i => cursor (update ws t w i)) =
    update (fun i => cursor (ws i)) t (cursor w) := by
  funext i
  by_cases h : i = t <;> simp [update,h]

private theorem putSaved (f : Index O A) (t : Bool) (j : Nat) (v : Option (Entry O A)) :
    (fun b i => saved (put f t j v b i)) =
    put (fun b i => saved (f b i)) t j (saved v) := by
  funext b i
  simp only [put]
  split <;> rfl

private theorem noWorkerChange (ws : Workers O A) (t : Bool) :
    update ws t (ws t) = ws := by
  funext b
  by_cases same : b = t <;> simp [update,same]

private theorem noEntryChange (f : Index O A) (t : Bool) (j : Nat) :
    put f t j (f t j) = f := by
  funext b i
  unfold put
  split
  · rename_i eq
    obtain ⟨rfl,rfl⟩ := eq
    rfl
  · rfl

theorem effect (ok : Correct s) (next : Allows d s e) :
    run d (view s) (ids [e]) = some (view (advance d s e)) := by
  cases next with
  | @call t op os idle todo =>
    have prior := (ok t).current
    rw [idle] at prior
    have old : saved (some (.called op (s.workers t).last) : Option (Entry O A)) =
        saved (s.index t (s.workers t).seq) := by rw [show s.index _ _ = none from prior]; rfl
    have same : cursor ((s.workers t).invoke op) = cursor (s.workers t) := by
      simp only [Worker.invoke,cursor,idle,todo,List.tail_cons]
      rw [← todo,← idle]
    change some (view s) = _
    simp only [advance,view,updateCursor,putSaved,same,old]
    rw [noWorkerChange (fun i => cursor (s.workers i)),
        noEntryChange (fun b i => saved (s.index b i))]
  | @ret t a ready =>
    have same : cursor (s.workers t).resume = cursor (s.workers t) := by
      simp [cursor,Worker.resume,ready]
    have old : saved ((s.index t (s.workers t).seq).map Entry.close) =
        saved (s.index t (s.workers t).seq) := by
      have prior := (ok t).current
      rw [ready] at prior
      obtain ⟨_,_,eq⟩ := prior
      rw [eq]
      rfl
    change some (view s) = _
    simp only [advance,view,updateCursor,putSaved,same,old]
    rw [noWorkerChange (fun i => cursor (s.workers i)),
        noEntryChange (fun b i => saved (s.index b i))]
  | @commit t op a z y wait effect =>
    change step d (view s) t = _
    simp only [advance,wait,effect,view,updateCursor,putSaved,step]
    have same : cursor (s.workers t) =
        ⟨op :: (s.workers t).todo,(s.workers t).seq,(s.workers t).last,.idle⟩ := by
      simp [cursor,wait]
    rw [same]
    simp only [effect]
    rfl

theorem project (ok : Correct s) (ext : Extension d s h u) :
    run d (view s) (ids h) = some (view u) := by
  induction ext with
  | empty => rfl
  | snoc head next ih =>
    unfold run ids at ih ⊢
    rw [List.filterMap_append,List.foldl_append,ih]
    exact effect (head.tracks ok) next

def read (c : Source O A) (d : Model O A X) := run d (view (start c d))

theorem reconstruct (trace : Trace c d ws h x) :
    read c d (ids h) = some (view (replay c d h)) :=
  project initial (agree trace).run

/-- At the join, every saved entry really is returned. No uncommitted
call or owed response is being suppressed at this boundary. -/
theorem terminal (ok : Correct s) (idle : ∀ b, (s.workers b).pc = .idle) :
    view s = ⟨s.workers,s.current,s.index⟩ := by
  unfold view
  congr 1
  · funext b
    simp [cursor,idle]
  · funext b i
    have tracks := ok b
    by_cases past : i < (s.workers b).seq
    · obtain ⟨_,_,_,_,eq⟩ := tracks.past i past
      rw [eq]
      rfl
    · have absent : s.index b i = none := by
        by_cases eq : i = (s.workers b).seq
        · subst i
          have now := tracks.current
          rw [idle] at now
          exact now
        exact tracks.future i (by omega)
      rw [absent]
      rfl

def output (s : Boundary O A X) : Summary O A X := ⟨s.workers,s.current,s.index⟩

theorem completed (trace : Trace c d ws h x) (done : ∀ t, (ws t).complete) :
    read c d (ids h) = some (output (replay c d h)) := by
  rw [reconstruct trace,terminal (track trace)]
  · rfl
  intro b
  rw [(agree trace).workers]
  exact (done b).1

theorem quota (trace : Trace c d ws h x) (b : Bool) :
    (ids h).count b + (cursor (ws b)).todo.length = (c.scripts b).length := by
  induction trace with
  | empty => simp [ids,cursor,Source.workers]
  | @call ws h x t o os _ idle todo ih =>
    by_cases same : b = t
    · subst b
      simpa [ids,List.filterMap_cons,who,cursor,Worker.invoke,idle,todo] using ih
    · simpa [ids,List.filterMap_cons,who,update_other _ _ same] using ih
  | @commit ws h x t o a z y _ wait effect ih =>
    by_cases same : b = t
    · subst b
      simp [ids,List.filterMap_append,who,cursor,Worker.save,Worker.resume,wait] at ih ⊢
      omega
    · simp [ids,List.filterMap_append,who,update_other _ _ same,Ne.symm same] at ih ⊢
      exact ih
  | @ret ws h x t a _ ready ih =>
    by_cases same : b = t
    · subst b
      simpa [ids,List.filterMap_cons,who,cursor,Worker.resume,ready] using ih
    · simpa [ids,List.filterMap_cons,who,update_other _ _ same] using ih

theorem serial (c : Source O A) (d : Model O A X) (ts : List Bool)
    (fits : ∀ b, ts.count b ≤ (c.scripts b).length) :
    ∃ ws h x, Trace c d ws h x ∧ (∀ b, (ws b).pc = .idle) ∧ ids h = ts := by
  rw [← List.reverse_reverse ts] at fits ⊢
  generalize ts.reverse = rest at fits ⊢
  induction rest with
  | nil => exact ⟨_,_,_,.empty,fun _ => rfl,rfl⟩
  | cons t ts ih =>
    rw [List.reverse_cons] at fits ⊢
    obtain ⟨ws,h,x,tr,idle,eq⟩ := ih (fun b => by
      have le := fits b
      rw [List.count_append] at le
      omega)
    have next := quota tr t
    rw [eq,cursor,idle] at next
    have le := fits t
    simp at le
    cases todo : (ws t).todo with
    | nil => simp [todo] at next; omega
    | cons o os =>
      obtain ⟨⟨a,z⟩,y,eff⟩ := (show ∃ az y, d.apply t o (ws t).last x = (az,y) from ⟨_,_,rfl⟩)
      have call := tr.call (idle t) todo
      have written := call.commit (t:=t) (op:=o) (a:=a) (z:=z) (y:=y)
        (by simp [Worker.invoke]) (by simpa [Worker.invoke] using eff)
      have ret := written.ret (t:=t) (a:=a) (by simp [Worker.save])
      refine ⟨_,_,_,ret,?_,?_⟩
      · intro b
        by_cases same : b = t
        · subst b; simp [Worker.resume]
        · simp [update_other _ _ same,idle]
      · simp [ids,List.filterMap_append] at eq ⊢
        exact congrArg (· ++ [t]) eq

def Full (c : Source O A) (ts : List Bool) := ∀ b, ts.count b = (c.scripts b).length

theorem full_iff (c : Source O A) (d : Model O A X) (ts : List Bool) :
    Full c ts ↔ ∃ h, Complete c d h ∧ ids h = ts := by
  constructor
  · intro all
    obtain ⟨ws,h,x,tr,idle,eq⟩ := serial c d ts (fun b => Nat.le_of_eq (all b))
    refine ⟨h,⟨ws,x,tr,fun b => ⟨idle b,?_⟩⟩,eq⟩
    have same := quota tr b
    simp [eq,cursor,idle,all b] at same
    exact same
  · rintro ⟨h,⟨ws,x,tr,done⟩,rfl⟩ b
    simpa [cursor,(done b).1,(done b).2] using quota tr b

/-- One bit for each commit, regardless of internal scheduling. -/
theorem bits (trace : Trace c d ws h x) (done : ∀ t, (ws t).complete) :
    (ids h).length = Counters.count c := by
  rw [← (total (fun _ => 0) trace done).2.1]
  suffices ∀ g : Log O A, (ids g).length = g.countP Counters.isCommit from this h
  intro g
  induction g with
  | nil => rfl
  | cons e g ih =>
    cases e <;> simp [ids,List.filterMap_cons,who,List.countP_cons,Counters.isCommit] at ih ⊢ <;> omega

/-- Recover the exact price even on unfinished traces by preserving unpaid work. -/
theorem price (rate : O → Nat) (trace : Trace c d ws h x) {u : Summary O A X}
    (hit : read c d (ids h) = some u) :
    bill c d rate h = outstanding rate c.workers - outstanding rate u.workers := by
  have same (w : Worker O A) : unpaid rate (cursor w) = unpaid rate w := by
    cases pc : w.pc <;> simp [cursor,pc,Worker.resume,unpaid,Nat.add_comm]
  obtain rfl := Option.some.inj (hit.symm.trans (reconstruct trace))
  have old := balance rate trace
  simp only [view,(agree trace).workers,outstanding,same] at old ⊢
  omega

/-- Only a full script can certify a final snapshot. No completion is
asserted for a particular pending log with the same commit projection. -/
def finish (c : Source O A) (d : Model O A X) (ts : List Bool) :=
  if ts.count false = (c.scripts false).length ∧ ts.count true = (c.scripts true).length
  then read c d ts else none

theorem finish_iff {ts : List Bool} {v : Summary O A X} :
    finish c d ts = some v ↔
    ∃ h, Complete c d h ∧ ids h = ts ∧ output (replay c d h) = v := by
  unfold finish
  constructor
  · intro hit
    split at hit
    · rename_i enough
      have all : Full c ts := by
        intro b
        cases b
        · exact enough.1
        · exact enough.2
      obtain ⟨g,⟨w,y,tr,done⟩,eq⟩ := (full_iff c d ts).mp all
      rw [← eq,completed tr done] at hit
      exact ⟨g,⟨w,y,tr,done⟩,eq,Option.some.inj hit⟩
    · contradiction
  · rintro ⟨g,done,rfl,rfl⟩
    have full := (full_iff c d (ids g)).mpr ⟨g,done,rfl⟩
    obtain ⟨w,y,tr,ok⟩ := done
    exact (ite_eq_left ⟨full false,full true⟩).trans (completed tr ok)

theorem determinate {g : Log O A} (left : Complete c d h) (right : Complete c d g)
    (same : ids h = ids g) :
    output (replay c d h) = output (replay c d g) :=
  Option.some.inj ((finish_iff.mpr ⟨h,left,same,rfl⟩).symm.trans
    (finish_iff.mpr ⟨g,right,rfl,rfl⟩))

#print axioms effect
#print axioms project
#print axioms reconstruct
#print axioms terminal
#print axioms completed
#print axioms quota
#print axioms serial
#print axioms full_iff
#print axioms bits
#print axioms price
#print axioms finish_iff
#print axioms determinate
end Theseus.Framework.Protocol.Commits
