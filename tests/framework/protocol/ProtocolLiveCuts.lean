import ProtocolLive
import ProtocolCommitCases

/-! Tight size for supplementary information, conditional on the exact
    word of committing workers. Only reconstructing the index is required.
    Each cut below has a physical path through the same FIFO program. -/
namespace ProtocolCheck.LiveCuts
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol Commits FIFO

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

abbrev Key := Stage × Stage
abbrev History := Log Op Answer

def possible (g : History) :=
  ∃ b, Path program parallel (.boot (initial program)) (.running b) ∧ b.log = g

def ledger (g : History) := (replay parallel (model 1) g).index

def tag (g : History) : Key :=
  let w := (replay parallel (model 1) g).workers
  (stage (w false),stage (w true))

def restoreIndex (ts : List Bool) (p : Key) :=
  (observe parallel (model 1) ts (fun t => if t then p.2 else p.1)).map Summary.index

theorem sufficient {g : History} (path : possible g) :
    restoreIndex (ids g) (tag g) = some (ledger g) := by
  have hit : Compressed.read parallel (model 1) (g.map Schedule.actor) = some g :=
    (Delivery.read_iff QueueCheck.plan).mpr ⟨rfl,path⟩
  obtain ⟨_,_,_,proof⟩ := Compressed.exactRead.mp hit
  have eq : (fun t : Bool => if t then (tag g).2 else (tag g).1) =
      fun t => stage ((replay parallel (model 1) g).workers t) := by
    funext t
    cases t <;> rfl
  unfold restoreIndex
  rw [eq,proof.agreement.workers,live proof.trace]
  rfl

/-- After committing once per worker, choose to owe the first reply,
    return it, or also issue the second call. No additional commit. -/
def extra (t : Bool) : Stage → List Bool
  | .owing => []
  | .free => [t]
  | .calling => [t,t]

def actors (k : Key) :=
  [true,false,true,false] ++ extra false k.1 ++ extra true k.2

def suffix (t : Bool) (a : Answer) (o : Op) : Stage → History
  | .owing => []
  | .free => [.ret t 0 a]
  | .calling => [.ret t 0 a,.call t 1 123 o]

def cut (k : Key) : History :=
  Delivery.Cases.first.take 4 ++ suffix false (.pushed true) .pop k.1 ++
    suffix true (.popped false 123) (.push 20) k.2

def identify (f : Entries Op Answer) : Stage :=
  match f 0, f 1 with
  | some (.saved _ _ _ _ false), _ => .owing
  | _, some (.called ..) => .calling
  | _, _ => .free

def phases (f : Index Op Answer) := (identify (f false),identify (f true))

theorem nine (k : Key) :
    possible (cut k) ∧ ids (cut k) = [true,false] ∧ phases (ledger (cut k)) = k := by
  have actual : Compressed.read parallel (model 1) (actors k) = some (cut k) := by
    obtain ⟨l,r⟩ := k
    cases l <;> cases r <;> rfl
  refine ⟨((Delivery.read_iff QueueCheck.plan).mp actual).2,?_⟩
  obtain ⟨l,r⟩ := k
  cases l <;> cases r <;> exact ⟨rfl,rfl⟩

def keys : List Key :=
  [(.free,.free),(.free,.calling),(.free,.owing),
   (.calling,.free),(.calling,.calling),(.calling,.owing),
   (.owing,.free),(.owing,.calling),(.owing,.owing)]

theorem enough : keys.length = 9 ∧ ∀ g, possible g →
    tag g ∈ keys ∧ restoreIndex (ids g) (tag g) = some (ledger g) := by
  refine ⟨rfl,fun g path => ⟨?_,sufficient path⟩⟩
  obtain ⟨l,r⟩ := tag g
  cases l <;> cases r <;> decide

private theorem fits {α : Type} [DecidableEq α] {l m : List α} (uniq : l.Nodup) (incl : l ⊆ m) :
    l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp uniq
    have mem := incl (List.mem_cons_self (a:=x) (l:=xs))
    have lt : xs.length ≤ (m.erase x).length := by
      apply ih rest
      intro a ha
      have ne : a ≠ x := by rintro rfl; exact fresh ha
      exact (List.mem_erase_of_ne ne).mpr (incl (List.mem_cons_of_mem x ha))
    rw [List.length_erase_of_mem mem] at lt
    have size := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

/-- The encoder may inspect the whole original log. A decoder with
    access to the commit word and the code must still distinguish nine
    values of the code at one fixed word. -/
theorem necessary {α : Type} [DecidableEq α] (alphabet : List α)
    (encode : History → α) (decode : List Bool → α → Option (Index Op Answer))
    (correct : ∀ g, possible g → encode g ∈ alphabet ∧
      decode (ids g) (encode g) = some (ledger g)) :
    9 ≤ alphabet.length := by
  let f := fun k => encode (cut k)
  have witness (k) : f k ∈ alphabet ∧ decode [true,false] (f k) = some (ledger (cut k)) := by
    have hit := correct (cut k) (nine k).1
    rw [(nine k).2.1] at hit
    exact hit
  have inj : Function.Injective f := by
    intro i j same
    have eq := (witness i).2
    rw [same,(witness j).2] at eq
    exact (nine i).2.2.symm.trans
      ((congrArg phases (Option.some.inj eq)).symm.trans (nine j).2.2)
  have uniq : (keys.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj eq))
      (show keys.Nodup from by decide))
  have incl : keys.map f ⊆ alphabet := by
    intro a mem
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp mem
    exact (witness k).1
  have size := fits uniq incl
  rw [List.length_map] at size
  exact size

#print axioms sufficient
#print axioms nine
#print axioms enough
#print axioms necessary
end ProtocolCheck.LiveCuts
