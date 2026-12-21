import ProtocolEnumeration
import ProtocolCompressed
import ProtocolFinish

/-! Link the exact public language to the two imported programs. -/
namespace ProtocolCheck.Delivery
open Theseus Framework Library.Concurrent
open Theseus.Framework.Protocol Schedule

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {rate : O → Nat} {Q : Log O A → Int → Prop}
    {s : Boundary O A X} {h : Log O A} {ids : List Bool}

open Library

theorem read_iff (plan : Plan p c d r Q rate) :
    Compressed.read c d ids = some h ↔
    h.map actor = ids ∧ ∃ b, Path p c (.boot (initial p)) (.running b) ∧ b.log = h := by
  rw [Compressed.exactRead]
  constructor
  · rintro ⟨same,ws,x,ledger⟩
    obtain ⟨_,_,_,⟨⟨_,path⟩,_,_⟩⟩ := trace plan ledger.trace
    exact ⟨same,_,path,ledger.agreement.log⟩
  · rintro ⟨same,b,path,rfl⟩
    obtain ⟨x,ledger,_⟩ := (plan.all path).2.2
    exact ⟨same,_,x,ledger⟩

theorem cellClosed {g : Log Unit Int} : Closed Cell.program Cell.config g :=
  fun path => ⟨2,(Scalar.finish path).1⟩

theorem scalar_run {g : Log Unit Int} (mem : g ∈ histories Cell.config (Cell.model 0)) :
    cost Cell.config Scalar.rate = 0 ∧
    Run Cell.program Cell.config (Cell.model 0) Scalar.rate g 2 := by
  obtain ⟨z,run⟩ := paid_run Scalar.plan cellClosed mem
  obtain ⟨_,endPath⟩ := run.terminal
  obtain rfl := Outcome.normal.inj (Scalar.complete endPath).1
  exact ⟨rfl,run⟩

theorem scalar :
    let all := histories Cell.config (Cell.model 0)
    all.Nodup ∧ all.length = 20 ∧ ∀ h, h ∈ all ↔
      ∃ es, Path Cell.program Cell.config (.boot (initial Cell.program))
        (.finish h es (.final (.normal 2))) := by
  refine ⟨distinct _ _,(count _ _).trans rfl,?_⟩
  intro h
  have iff := final_iff (h:=h) Scalar.plan cellClosed
  constructor
  · intro mem
    obtain ⟨es,z,path⟩ := iff.mp mem
    obtain rfl := Outcome.normal.inj (Scalar.complete path).1
    exact ⟨es,path⟩
  · rintro ⟨es,path⟩
    exact iff.mpr ⟨es,2,path⟩

namespace Queue
open FIFO

/-- Determinism of the independent linearization specification. Its
    commit retrieves the operation from the cursor before the event. -/
private def step (n : Nat) (past : History.Log × List Int) (e : History.Event) :
    History.Log × List Int :=
  (past.1 ++ [e], match e with
    | .commit i _ =>
      match History.cursor past.1 i.tid with
      | .called _ op => (Fifo.step n past.2 op).2
      | _ => past.2
    | _ => past.2)

theorem fold {n : Nat} {g : History.Log} {before after : List Int}
    (ok : History.Schedule n g before after) :
    g.foldl (step n) ([],before) = (g,after) := by
  induction ok with
  | empty => rfl
  | call _ ih | ret _ ih => rw [List.foldl_append,ih]; rfl
  | commit _ pc eq ih =>
    simp only [List.foldl_append,ih,List.foldl_cons,List.foldl_nil,step,pc,eq]

theorem unique {n : Nat} {g : Log Op Answer} {a b : Int}
    (left : Result n g a) (right : Result n g b) : a = b := by
  obtain ⟨x,l,_,rfl⟩ := left
  obtain ⟨y,r,_,rfl⟩ := right
  rw [(Prod.mk.inj ((fold l).symm.trans (fold r))).2]

abbrev all := histories parallel (model 1)

theorem closed {g : Log Op Answer} : Closed program parallel g := by
  intro es m path
  obtain ⟨z,_,tail,_⟩ := QueueCheck.finish path
  exact ⟨z,tail⟩

theorem result_iff {g : Log Op Answer} {z : Int} :
    (g ∈ all ∧ z = (replay parallel (model 1) g).current.length) ↔
    ∃ es, Path program parallel (.boot (initial program)) (.finish g es (.final (.normal z))) := by
  have read (mem : g ∈ all) : Result 1 g (replay parallel (model 1) g).current.length := by
    obtain ⟨ws,x,tr,_⟩ := history_iff.mp mem
    rw [(agree tr).model]
    exact FIFO.result (cfg:=Setup.parallel) (ops:=parallelOps) tr
  constructor
  · rintro ⟨mem,rfl⟩
    obtain ⟨z,run⟩ := paid_run QueueCheck.plan closed mem
    obtain ⟨es,path⟩ := run.terminal
    obtain ⟨_,_,_,result,eq,_⟩ := (QueueCheck.complete path).2.2
    rw [← unique result (read mem),← Outcome.normal.inj eq]
    exact ⟨es,path⟩
  · rintro ⟨es,path⟩
    have mem : g ∈ all := history_iff.mpr (QueueCheck.plan.all path).1.1
    obtain ⟨_,_,_,result,eq,_⟩ := (QueueCheck.complete path).2.2
    exact ⟨mem,(Outcome.normal.inj eq).trans (unique result (read mem))⟩

theorem fifo_run {g : Log Op Answer} (mem : g ∈ all) :
    cost parallel QueueCheck.rate = 6 ∧
    Run program parallel (model 1) QueueCheck.rate g (replay parallel (model 1) g).current.length := by
  obtain ⟨z,run⟩ := paid_run QueueCheck.plan closed mem
  rw [← (result_iff.mpr run.terminal).2]
  exact ⟨rfl,run⟩

theorem fifo :
    all.Nodup ∧ all.length = 924 ∧ ∀ g, g ∈ all ↔
      ∃ es z, Path program parallel (.boot (initial program))
        (.finish g es (.final (.normal z))) :=
  ⟨distinct _ _,(count _ _).trans rfl,fun _ => final_iff QueueCheck.plan closed⟩
end Queue

#print axioms read_iff
#print axioms scalar_run
#print axioms Queue.fifo_run
#print axioms scalar
#print axioms Queue.result_iff
#print axioms Queue.fifo
end ProtocolCheck.Delivery
