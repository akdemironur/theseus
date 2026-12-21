import Theseus.Framework.ProtocolTotals
import ProtocolQuota
import ProtocolShuffle
import ProtocolDelivery

/-! Public histories from the worker choices. Multiplicity counts histories
    with the full caller identities, not instruction paths or final values. -/
namespace ProtocolCheck.Delivery
open Theseus Framework Library.Concurrent
open Theseus.Framework.Protocol Schedule

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}
    {s : Boundary O A X} {h : Log O A} {ids : List Bool}

theorem decode_iff_path (plan : Plan p c d r Q rate) :
    decode d (start c d) ids = some s ↔
    s.log.map actor = ids ∧ replay c d s.log = s ∧
    ∃ pool, Path p c (.boot (initial p)) (.running pool) ∧ pool.log = s.log := by
  constructor
  · intro hit
    obtain ⟨ledger,same,eq⟩ := accepts hit
    obtain ⟨_,_,_,⟨⟨_,path⟩,_,_⟩⟩ := trace plan ledger.trace
    rw [eq] at path
    exact ⟨same,eq,_,path,rfl⟩
  · rintro ⟨rfl,eq,b,path,same⟩
    obtain ⟨x,tr,_⟩ := (plan.all path).1.1
    rw [same] at tr
    rw [roundTrip tr,eq]

theorem allowed_iff_path (plan : Plan p c d r Q rate) :
    (ids.count false ≤ 3 * (c.scripts false).length ∧
      ids.count true ≤ 3 * (c.scripts true).length) ↔
    ∃ b, Path p c (.boot (initial p)) (.running b) ∧ b.log.map actor = ids := by
  change (ids.count false ≤ eventsLeft ((start c d).workers false) ∧
    ids.count true ≤ eventsLeft ((start c d).workers true)) ↔ _
  rw [← decode_iff]
  constructor
  · intro ok
    cases hit : decode d (start c d) ids with
    | none => contradiction
    | some s =>
      obtain ⟨same,_,b,path,log⟩ := (decode_iff_path plan).mp hit
      exact ⟨b,path,by rw [log,same]⟩
  · rintro ⟨b,path,rfl⟩
    obtain ⟨_,tr,_⟩ := (plan.all path).1.1
    rw [roundTrip tr]
    exact nofun

def words (c : Library.Concurrent.Source O A) :=
  Shuffle.shuffles (3 * (c.scripts false).length) (3 * (c.scripts true).length)

def histories (c : Library.Concurrent.Source O A) (d : Model O A X) : List (Log O A) :=
  (words c).filterMap fun ts => (decode d (start c d) ts).map (·.log)

theorem word_iff :
    ids ∈ words c ↔ ∃ h, Complete c d h ∧ h.map actor = ids := by
  rw [words,Shuffle.mem_iff,launch_complete_iff]

theorem project (c : Library.Concurrent.Source O A) (d : Model O A X) :
    (histories c d).map (List.map actor) = words c := by
  unfold histories
  suffices ∀ l : List (List Bool), (∀ ts ∈ l, ts ∈ words c) →
      (l.filterMap fun ts => (decode d (start c d) ts).map (·.log)).map (List.map actor) = l from
    this _ (fun _ ok => ok)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons ts l ih =>
    intro sub
    obtain ⟨h,⟨ws,x,tr,_⟩,same⟩ := (word_iff (d:=d)).mp (sub ts List.mem_cons_self)
    have hit := roundTrip tr
    rw [same] at hit
    rw [List.filterMap_cons,hit,Option.map_some,(agree tr).log]
    simp only [List.map_cons,same,ih (fun t ht => sub t (List.mem_cons_of_mem ts ht))]

theorem distinct (c : Library.Concurrent.Source O A) (d : Model O A X) :
    (histories c d).Nodup := by
  have h : ((histories c d).map (List.map actor)).Nodup := by
    rw [project]
    exact Shuffle.nodup _ _
  exact List.Pairwise.of_map _ (fun _ _ ne eq => ne (congrArg _ eq)) h

theorem count (c : Library.Concurrent.Source O A) (d : Model O A X) :
    (histories c d).length = Shuffle.pascal
      (3 * (c.scripts false).length) (3 * (c.scripts true).length) := by
  rw [← List.length_map (f := List.map actor),project,words,Shuffle.length]

theorem history_iff : h ∈ histories c d ↔ Complete c d h := by
  rw [histories,List.mem_filterMap]
  constructor
  · rintro ⟨ts,mem,eq⟩
    obtain ⟨g,⟨ws,x,tr,done⟩,same⟩ := (word_iff (d:=d)).mp mem
    rw [← same,roundTrip tr,Option.map_some,(agree tr).log] at eq
    exact Option.some.inj eq ▸ (show Complete c d g from ⟨ws,x,tr,done⟩)
  · rintro ⟨ws,x,tr,done⟩
    exact ⟨_,(word_iff (d:=d)).mpr ⟨h,⟨ws,x,tr,done⟩,rfl⟩,
      by rw [roundTrip tr,Option.map_some,(agree tr).log]⟩

def Closed (p : Program) (c : Library.Concurrent.Source O A) (h : Log O A) :=
  ∀ {es m}, Path p c (.boot (initial p)) (.finish h es (c.finish m)) →
    ∃ z, Logic.To p (c.finish m) (.final (.normal z))

def cost (c : Library.Concurrent.Source O A) (rate : O → Nat) :=
  (c.scripts false |>.map rate).sum + (c.scripts true |>.map rate).sum

def Run (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (rate : O → Nat) (h : Log O A) (z : Int) :=
  ∃ m out es events joined,
    Logic.To p c.setup (.live [] [] m) ∧
    Path p c (.boot (initial p)) (.running (pool (start c d) m es)) ∧
    Path p c (.running (pool (start c d) m es)) (.running (pool (replay c d h) out events)) ∧
    out.blocks.size = m.blocks.size + cost c rate ∧
    Path p c (.running (pool (replay c d h) out events)) (.finish h joined (c.finish out)) ∧
    Logic.To p (c.finish out) (.final (.normal z)) ∧
    Path p c (.boot (initial p)) (.finish h joined (.final (.normal z))) ∧
    ¬Race.DataRace joined

theorem paid_run (plan : Plan p c d r Q rate) (exit : Closed p c h)
    (mem : h ∈ histories c d) : ∃ z, Run p c d rate h z := by
  obtain ⟨ws,x,tr,done⟩ := history_iff.mp mem
  obtain ⟨m,out,es,setup,init,⟨⟨events,path⟩,_,paid⟩⟩ := realize plan (agree tr).run
  rw [(agree tr).log,(total rate tr done).1] at paid
  have suffix := join (Path.refl (p:=p) (c:=c)
    (s:=.running (pool (replay c d h) out events))) (by rw [(agree tr).workers]; exact done)
  rw [(agree tr).log] at suffix
  have joined := connect (connect init path) suffix
  obtain ⟨z,last⟩ := exit joined
  have final := joined.tail (choosePath last)
  exact ⟨z,m,out,es,events,_,setup,init,path,paid,suffix,last,final,final.raceFree⟩

theorem Run.terminal {z : Int} (run : Run p c d rate h z) :
    ∃ es, Path p c (.boot (initial p)) (.finish h es (.final (.normal z))) := by
  obtain ⟨_,_,_,_,es,_,_,_,_,_,_,path,_⟩ := run
  exact ⟨es,path⟩

/-- The teardown obligation is explicit. A proof of finite-prefix safety
    alone does not establish a terminating execution after both joins. -/
theorem final_iff (plan : Plan p c d r Q rate)
    (exit : Closed p c h) :
    h ∈ histories c d ↔ ∃ es z,
      Path p c (.boot (initial p)) (.finish h es (.final (.normal z))) := by
  constructor
  · intro mem
    obtain ⟨z,run⟩ := paid_run plan exit mem
    obtain ⟨es,path⟩ := run.terminal
    exact ⟨es,z,path⟩
  · rintro ⟨_,_,path⟩
    exact history_iff.mpr (plan.all path).1.1

#print axioms decode_iff_path
#print axioms allowed_iff_path
#print axioms distinct
#print axioms count
#print axioms final_iff
end ProtocolCheck.Delivery
