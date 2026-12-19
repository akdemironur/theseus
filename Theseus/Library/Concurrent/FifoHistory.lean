import Theseus.Library.Concurrent.FifoSource
import Theseus.Library.Concurrent.HistoryFIFO

/-! Preserve invocation identity and the worker's *old* output through
the three machine events. The cursor proof also covers prefixes ending
inside ordinary method instructions and after release before reply. -/
namespace Theseus.Library.Concurrent.FIFO

def projectEvent : Event Op Answer → History.Event
  | .call t seq old op => .call ⟨t.toNat,seq⟩ (request op old)
  | .commit t seq answer => .commit ⟨t.toNat,seq⟩ answer
  | .ret t seq answer => .ret ⟨t.toNat,seq⟩ answer

def project (h : Log Op Answer) : History.Log := h.map projectEvent

def Result (n : Nat) (h : Log Op Answer) (z : Int) : Prop :=
  ∃ xs, History.Schedule n (project h) [] xs ∧ History.Protocol (project h) ∧ z = xs.length

def Aligned (w : Worker Op Answer) (c : History.Cursor) : Prop :=
  match w.pc with
  | .idle => c = History.Cursor.idle w.seq
  | .wait op => c = History.Cursor.called w.seq (request op w.last)
  | .reply answer => ∃ o, c = History.Cursor.committed w.seq o answer

structure Prefix (n : Nat) (ws : Workers Op Answer) (h : History.Log) (xs : List Int) : Prop where
  schedule : History.Schedule n h [] xs
  protocol : History.Protocol h
  cursor : ∀ t, Aligned (ws t) (History.cursor h t.toNat)

variable {cfg : Setup.Config} {ops : Bool → List Op} {ws : Workers Op Answer}
  {h : Log Op Answer} {xs : List Int} {t u : Bool}

private theorem diff (ne : t ≠ u) : t.toNat ≠ u.toNat := by
  cases t <;> cases u <;> simp_all

theorem preserves (tr : Trace (source cfg ops) (model cfg.n) ws h xs) :
    Prefix cfg.n ws (project h) xs := by
  induction tr with
  | empty => exact ⟨.empty,.empty,fun _ => rfl⟩
  | @call ws h x t op os _ idle todo ih =>
    have wait := ih.cursor t
    simp only [Aligned,idle] at wait
    unfold project
    rw [List.map_append,List.map_singleton,projectEvent]
    refine ⟨.call ih.schedule,.call ih.protocol wait,?_⟩
    intro u
    by_cases same : u = t
    · subst u
      rw [update_self]
      exact History.cursor_call
    · rw [update_other _ _ same,History.cursor_other]
      exact ih.cursor u
      exact diff (Ne.symm same)
  | @commit ws h x t op a z y _ called step ih =>
    have active := ih.cursor t
    simp only [Aligned,called] at active
    have eq : Fifo.step cfg.n x (request op (ws t).last) = (a,y) := by
      have pair := congrArg (fun r => (r.1.1,r.2)) step
      exact pair
    unfold project
    rw [List.map_append,List.map_singleton,projectEvent]
    refine ⟨.commit ih.schedule active eq,.commit ih.protocol active,?_⟩
    intro u
    by_cases same : u = t
    · subst u
      rw [update_self]
      exact ⟨_,History.cursor_commit active⟩
    · rw [update_other _ _ same,History.cursor_other]
      exact ih.cursor u
      exact diff (Ne.symm same)
  | @ret ws h x t a _ ready ih =>
    have reply := ih.cursor t
    simp only [Aligned,ready] at reply
    obtain ⟨o,commit⟩ := reply
    unfold project
    rw [List.map_append,List.map_singleton,projectEvent]
    refine ⟨.ret ih.schedule,.ret ih.protocol commit,?_⟩
    intro u
    by_cases same : u = t
    · subst u
      rw [update_self]
      exact History.cursor_ret
    · rw [update_other _ _ same,History.cursor_other]
      exact ih.cursor u
      exact diff (Ne.symm same)

theorem history (tr : Trace (source cfg ops) (model cfg.n) ws h xs) :
    History.Schedule cfg.n (project h) [] xs ∧ History.Protocol (project h) :=
  ⟨(preserves tr).schedule,(preserves tr).protocol⟩

theorem result (tr : Trace (source cfg ops) (model cfg.n) ws h xs) :
    Result cfg.n h xs.length := ⟨xs,(history tr).1,(history tr).2,rfl⟩

theorem linearizes (tr : Trace (source cfg ops) (model cfg.n) ws h xs) :
    History.Linearizes cfg.n (project h) [] xs :=
  (history tr).1.linearizes (history tr).2

theorem capacity (tr : Trace (source cfg ops) (model cfg.n) ws h xs) : xs.length ≤ cfg.n :=
  (history tr).1.capacity (by simp)

theorem conservation (tr : Trace (source cfg ops) (model cfg.n) ws h xs) :
    ∃ l d q, History.Legal cfg.n [] l xs ∧ History.Explains (project h) l ∧
      History.Placed (project h) l ∧ History.Conserved cfg.n l xs d q :=
  (history tr).1.conservation (history tr).2

/-- A completed script has no pending operations. The idle cursor is
already at the sequence number following each recorded call. -/
theorem joined (tr : Trace (source cfg ops) (model cfg.n) ws h xs)
    (complete : ∀ t, (ws t).complete) {i : History.Id} {op : History.Op}
    (mem : History.Event.call i op ∈ project h) :
    ∃ a, History.Event.ret i a ∈ project h := by
  obtain ⟨e,_,eq⟩ := List.mem_map.mp mem
  cases e with
  | call t seq old action =>
    cases eq
    have idle := (preserves tr).cursor t
    simp only [Aligned,(complete t).1] at idle
    exact ((preserves tr).protocol.past (j:=⟨t.toNat,(ws t).seq⟩) mem rfl idle).2
  | commit | ret => contradiction

def callFor (t : Bool) : Event Op Answer → Option Op
  | .call u _ _ op => if u = t then some op else none
  | _ => none

theorem calls (tr : Trace (source cfg ops) (model cfg.n) ws h xs) (t : Bool) :
    h.filterMap (callFor t) ++ (ws t).todo = ops t := by
  induction tr with
  | empty => rfl
  | @call ws h x u op os prior idle todo ih =>
    by_cases same : t = u
    · subst u
      simp [callFor,Worker.invoke,todo] at ih ⊢
      exact ih
    · simp [callFor,same,Ne.symm same,ih]
  | @commit ws h x u op a z y prior ready step ih =>
    by_cases same : t = u
    · subst u; simp [callFor,Worker.save,ih,List.filterMap_cons]
    · simp [callFor,same,ih,List.filterMap_cons]
  | @ret ws h x u a prior ready ih =>
    by_cases same : t = u
    · subst u; simp [callFor,Worker.resume,ih,List.filterMap_cons]
    · simp [callFor,same,ih,List.filterMap_cons]

theorem scripts (tr : Trace (source cfg ops) (model cfg.n) ws h xs)
    (complete : ∀ t, (ws t).complete) (t : Bool) : h.filterMap (callFor t) = ops t := by
  simpa [(complete t).2] using calls tr t

theorem Result.bounds {n : Nat} {z : Int} (ok : Result n h z) : 0 ≤ z ∧ z ≤ n := by
  obtain ⟨xs,scheduled,_,rfl⟩ := ok
  have bound := scheduled.capacity (by simp)
  omega

theorem Result.explained {n : Nat} {z : Int} (ok : Result n h z) :
    ∃ xs l d q, z = xs.length ∧ History.Legal n [] l xs ∧
      History.Explains (project h) l ∧ History.Conserved n l xs d q := by
  obtain ⟨xs,scheduled,protocol,rfl⟩ := ok
  obtain ⟨l,d,q,legal,observed,_,flow⟩ := scheduled.conservation protocol
  exact ⟨xs,l,d,q,rfl,legal,observed,flow⟩

end Theseus.Library.Concurrent.FIFO
