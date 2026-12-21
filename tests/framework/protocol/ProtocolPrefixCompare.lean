import Theseus.Framework.ProtocolIdentity
import Theseus.Library.Concurrent.Adequacy
import Theseus.Library.Concurrent.CellEntry
import Theseus.Library.Concurrent.FifoSource

/-! Compare two ways to certify the same supplied trace at a pending cut.
    The public consumer takes the original Verified contract. Concrete
    scheduler witnesses and application links are in ProtocolPrefixAudit. -/
namespace ProtocolCheck.Prefix
open Theseus Framework Library Library.Concurrent
open Theseus.Framework.Protocol

variable {O A X : Type} {c : Source O A} {d : Model O A X} {ws : Workers O A}
  {x : X} {h tail : Log O A} {s u : Boundary O A X}

/-- Check the full identity transition, as well as admission, for each event. -/
inductive Steps (d : Model O A X) (s : Boundary O A X) :
    Log O A → Boundary O A X → Prop
  | empty : Steps d s [] s
  | snoc {h u e} : Steps d s h u → Allows d u e →
      Transition d u (advance d u e) e → Steps d s (h ++ [e]) (advance d u e)

theorem Steps.extension (run : Steps d s h u) : Extension d s h u := by
  induction run with
  | empty => exact .empty
  | snoc _ event _ ih => exact .snoc ih event

/-- A suffix has exactly the same boundary as the prefix, including the
    history, model, worker cursors, saved outputs and complete identity map. -/
structure Report (c : Source O A) (d : Model O A X) (ws : Workers O A)
    (h tail : Log O A) (x : X) : Prop where
  agrees : Agreement c d ws (h ++ tail) x
  before : Steps d (start c d) h (replay c d h)
  after : Steps d (replay c d h) tail (replay c d (h ++ tail))
  pending : Correct (replay c d h)
  final : Correct (replay c d (h ++ tail))
  preserved : ∀ t i, Grows ((replay c d h).index t i) ((replay c d (h ++ tail)).index t i)

def Check (c : Source O A) (d : Model O A X) (h tail : Log O A) :=
  ∀ {ws x}, Trace c d ws (h ++ tail) x → Report c d ws h tail x

/-- Independent of either implementation and of the method providers.
    Keep both the launch safety and race conclusions. -/
theorem client {p : Program} {r : Resources X} {Q : Log O A → Int → Prop}
    {es : List Race.Event} {state : State} (good : Verified p c d r Q)
    (check : Check c d h tail)
    (path : Path p c (.boot (initial p)) (.finish (h ++ tail) es state)) :
    Safe p c d Q (.finish (h ++ tail) es state) ∧ ¬Race.DataRace es ∧
    ∃ ws x, Trace c d ws (h ++ tail) x ∧ (∀ t, (ws t).complete) ∧ Report c d ws h tail x := by
  obtain ⟨safe,race⟩ := good.adequacy path
  obtain ⟨ws,x,tr,done⟩ := safe.1
  exact ⟨safe,race,ws,x,tr,done,check tr⟩

/-- Fixed inputs. The cut is immediately after the first commitment. -/
def cellHead : Log Unit Int :=
  [.call false 0 0 (),.call true 0 0 (),.commit false 0 1]
def cellTail : Log Unit Int := [.ret false 0 1,.commit true 0 2,.ret true 0 2]

open FIFO in
def fifoHead : Log Op Answer :=
  [.call false 0 123 (.push 10),.call true 0 123 .pop,
   .commit false 0 (.pushed true),.ret false 0 (.pushed true),
   .call false 1 123 .pop,.commit false 1 (.popped true 10),.ret false 1 (.popped true 10),
   .commit true 0 (.popped false 123)]

open FIFO in
def fifoTail : Log Op Answer :=
  [.ret true 0 (.popped false 123),.call true 1 123 (.push 20),
   .commit true 1 (.pushed true),.ret true 1 (.pushed true)]

namespace Explicit

/-- Align the replay projections with the supplied trace by hand. -/
theorem align (tr : Trace c d ws h x) :
    (replay c d h).workers = ws ∧ (replay c d h).current = x := by
  induction tr with
  | empty => exact ⟨rfl,rfl⟩
  | call _ _ _ ih | ret _ _ ih =>
    unfold replay at ih ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,ih.1,ih.2,and_self]
  | commit _ wait effect ih =>
    unfold replay at ih ⊢
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,ih.1,ih.2,
      wait,effect,and_self]

theorem assemble (tr : Trace c d ws (h ++ tail) x)
    (first : Steps d (start c d) h (replay c d h))
    (last : Steps d (replay c d h) tail (replay c d (h ++ tail)))
    (pending : Correct (replay c d h)) (final : Correct (replay c d (h ++ tail)))
    (preserved : ∀ t i, Grows ((replay c d h).index t i)
      ((replay c d (h ++ tail)).index t i)) : Report c d ws h tail x := by
  have run := first.extension.append last.extension
  obtain ⟨workers,model⟩ := align tr
  exact ⟨⟨run,workers,run.exact.2,model⟩,first,last,pending,final,preserved⟩

/-- Two finite tables. All other sequence numbers must be absent. -/
def table (left right : List (Entry O A)) : Index O A :=
  fun t i => if t then right[i]? else left[i]?

theorem same (workers : s.workers = u.workers) (log : s.log = u.log)
    (model : s.current = u.current) (index : s.index = u.index) : s = u := by
  cases s; cases u
  simp only [Boundary.mk.injEq] at *
  exact ⟨workers,log,model,index⟩

def cellCut : Boundary Unit Int Int :=
  ⟨fun t => if t then ⟨[],0,0,.wait ()⟩ else ⟨[],0,0,.reply 1⟩,
   cellHead,1,table [.saved () 0 1 0 false] [.called () 0]⟩

def cellEnd : Boundary Unit Int Int :=
  ⟨fun _ => ⟨[],1,0,.idle⟩,cellHead ++ cellTail,2,
   table [.saved () 0 1 0 true] [.saved () 0 2 0 true]⟩

theorem cellBefore :
    Steps (Cell.model 0) (start Cell.config (Cell.model 0)) cellHead
      (replay Cell.config (Cell.model 0) cellHead) := by
  have a := Steps.empty (d:=Cell.model 0) (s:=start Cell.config (Cell.model 0))
  have b := a.snoc (.call (t:=false) (op:=()) (os:=[]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have c := b.snoc (.call (t:=true) (op:=()) (os:=[]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact c.snoc (.commit (t:=false) (op:=()) (a:=1) (z:=0) (y:=1) rfl rfl)
    ⟨(),0,0,rfl,rfl,rfl,rfl,rfl⟩

theorem cellAfter :
    Steps (Cell.model 0) (replay Cell.config (Cell.model 0) cellHead) cellTail
      (replay Cell.config (Cell.model 0) (cellHead ++ cellTail)) := by
  have a := Steps.empty (d:=Cell.model 0) (s:=replay Cell.config (Cell.model 0) cellHead)
  have b := a.snoc (.ret (t:=false) (a:=1) rfl) ⟨(),0,0,rfl,rfl,rfl,rfl,rfl⟩
  have c := b.snoc (.commit (t:=true) (op:=()) (a:=2) (z:=0) (y:=2) rfl rfl)
    ⟨(),0,0,rfl,rfl,rfl,rfl,rfl⟩
  exact c.snoc (.ret (t:=true) (a:=2) rfl) ⟨(),0,0,rfl,rfl,rfl,rfl,rfl⟩

theorem cell : Check Cell.config (Cell.model 0) cellHead cellTail := by
  intro ws x tr
  have cut : replay Cell.config (Cell.model 0) cellHead = cellCut := by
    refine same ?_ rfl rfl ?_
    · funext t; cases t <;> rfl
    · funext t i; cases t <;> cases i <;> rfl
  have finish : replay Cell.config (Cell.model 0) (cellHead ++ cellTail) = cellEnd := by
    refine same ?_ rfl rfl ?_
    · funext t; cases t <;> rfl
    · funext t i; cases t <;> cases i <;> rfl
  refine assemble tr cellBefore cellAfter ?_ ?_ ?_
  · rw [cut]
    intro t
    cases t
    · exact ⟨fun i h => by cases i <;> first | rfl | omega,
        ⟨(),0,rfl⟩,fun i h => False.elim (Nat.not_lt_zero i h)⟩
    · exact ⟨fun i h => by cases i <;> first | rfl | omega,
        rfl,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  · rw [finish]
    intro t
    refine ⟨?_,by cases t <;> rfl,?_⟩
    · intro i gt; change 1 < i at gt
      cases i <;> cases t <;> first | rfl | omega
    · intro i lt; change i < 1 at lt
      have eq : i = 0 := by omega
      subst i
      cases t
      · exact ⟨(),0,1,0,rfl⟩
      · exact ⟨(),0,2,0,rfl⟩
  · rw [cut,finish]
    intro t i
    cases t <;> cases i
    · exact .close ..
    · exact .same _
    · exact .publish ..
    · exact .same _

open FIFO

def fifoCut : Boundary Op Answer (List Int) :=
  ⟨fun t => if t then ⟨[.push 20],0,123,.reply (.popped false 123)⟩ else ⟨[],2,10,.idle⟩,
   fifoHead,[],table [.saved (.push 10) 123 (.pushed true) 123 true,
     .saved .pop 123 (.popped true 10) 10 true] [.saved .pop 123 (.popped false 123) 123 false]⟩

def fifoEnd : Boundary Op Answer (List Int) :=
  ⟨fun t => if t then ⟨[],2,123,.idle⟩ else ⟨[],2,10,.idle⟩,
   fifoHead ++ fifoTail,[20],table [.saved (.push 10) 123 (.pushed true) 123 true,
     .saved .pop 123 (.popped true 10) 10 true] [.saved .pop 123 (.popped false 123) 123 true,
     .saved (.push 20) 123 (.pushed true) 123 true]⟩

theorem fifoBefore : Steps (model 1) (start parallel (model 1)) fifoHead
    (replay parallel (model 1) fifoHead) := by
  have a := Steps.empty (d:=model 1) (s:=start parallel (model 1))
  have b := a.snoc (.call (t:=false) (op:=.push 10) (os:=[.pop]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have c := b.snoc (.call (t:=true) (op:=.pop) (os:=[.push 20]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have d := c.snoc (.commit (t:=false) (op:=.push 10) (a:=.pushed true) (z:=123) (y:=[10]) rfl rfl)
    ⟨.push 10,123,123,rfl,rfl,rfl,rfl,rfl⟩
  have e := d.snoc (.ret (t:=false) (a:=.pushed true) rfl)
    ⟨.push 10,123,123,rfl,rfl,rfl,rfl,rfl⟩
  have f := e.snoc (.call (t:=false) (op:=.pop) (os:=[]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have g := f.snoc (.commit (t:=false) (op:=.pop) (a:=.popped true 10) (z:=10) (y:=[]) rfl rfl)
    ⟨.pop,123,10,rfl,rfl,rfl,rfl,rfl⟩
  have h := g.snoc (.ret (t:=false) (a:=.popped true 10) rfl)
    ⟨.pop,123,10,rfl,rfl,rfl,rfl,rfl⟩
  have last := h.snoc (.commit (t:=true) (op:=.pop) (a:=.popped false 123) (z:=123) (y:=[]) rfl rfl)
    ⟨.pop,123,123,rfl,rfl,rfl,rfl,rfl⟩
  exact last

theorem fifoAfter : Steps (model 1) (replay parallel (model 1) fifoHead) fifoTail
    (replay parallel (model 1) (fifoHead ++ fifoTail)) := by
  have a := Steps.empty (d:=model 1) (s:=replay parallel (model 1) fifoHead)
  have b := a.snoc (.ret (t:=true) (a:=.popped false 123) rfl)
    ⟨.pop,123,123,rfl,rfl,rfl,rfl,rfl⟩
  have c := b.snoc (.call (t:=true) (op:=.push 20) (os:=[]) rfl rfl) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have d := c.snoc (.commit (t:=true) (op:=.push 20) (a:=.pushed true) (z:=123) (y:=[20]) rfl rfl)
    ⟨.push 20,123,123,rfl,rfl,rfl,rfl,rfl⟩
  have last := d.snoc (.ret (t:=true) (a:=.pushed true) rfl)
    ⟨.push 20,123,123,rfl,rfl,rfl,rfl,rfl⟩
  exact last

theorem fifo : Check parallel (model 1) fifoHead fifoTail := by
  intro ws x tr
  have cut : replay parallel (model 1) fifoHead = fifoCut := by
    refine same ?_ rfl rfl ?_
    · funext t; cases t <;> rfl
    · funext t i; cases t <;> cases i <;> first | rfl | (rename_i i; cases i <;> rfl)
  have finish : replay parallel (model 1) (fifoHead ++ fifoTail) = fifoEnd := by
    refine same ?_ rfl rfl ?_
    · funext t; cases t <;> rfl
    · funext t i; cases t <;> cases i <;> first | rfl | (rename_i i; cases i <;> rfl)
  refine assemble tr fifoBefore fifoAfter ?_ ?_ ?_
  · rw [cut]
    intro t
    cases t
    · refine ⟨?_,rfl,?_⟩
      · intro i gt; change 2 < i at gt
        cases i with
        | zero => omega
        | succ i => cases i <;> first | rfl | omega
      · intro i lt; change i < 2 at lt
        rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
        · exact ⟨.push 10,123,.pushed true,123,rfl⟩
        · exact ⟨.pop,123,.popped true 10,10,rfl⟩
    · exact ⟨fun i h => by cases i <;> first | rfl | omega,
        ⟨.pop,123,rfl⟩,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  · rw [finish]
    intro t
    refine ⟨?_,by cases t <;> rfl,?_⟩
    · intro i gt; cases t <;> change 2 < i at gt <;> cases i with
      | zero => omega
      | succ i => cases i <;> first | rfl | omega
    · intro i lt
      cases t <;> change i < 2 at lt <;> rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact ⟨.push 10,123,.pushed true,123,rfl⟩
      · exact ⟨.pop,123,.popped true 10,10,rfl⟩
      · exact ⟨.pop,123,.popped false 123,123,rfl⟩
      · exact ⟨.push 20,123,.pushed true,123,rfl⟩
  · rw [cut,finish]
    intro t i
    cases t
    · exact .same _
    · cases i
      · exact .close ..
      · exact .new _

end Explicit

namespace Inferred

theorem steps (run : Extension d s h u) (cursor : Correct s) : Steps d s h u := by
  induction run with
  | empty => exact .empty
  | snoc before next ih => exact .snoc ih next (records (before.tracks cursor) next)

/-- The source trace and split point are the only per-use proof inputs. -/
theorem check : Check c d h tail := by
  intro ws x tr
  obtain ⟨pre,suffix,grows⟩ := prefixLaw (h:=h) (suffix:=tail) tr
  have pending := track pre
  exact ⟨agree tr,steps (agree pre).run Protocol.initial,steps suffix pending,
    pending,track tr,grows⟩

theorem cell : Check Cell.config (Cell.model 0) cellHead cellTail := check
theorem fifo : Check FIFO.parallel (FIFO.model 1) fifoHead fifoTail := check

end Inferred

#print axioms client
#print axioms Explicit.cell
#print axioms Explicit.fifo
#print axioms Inferred.cell
#print axioms Inferred.fifo

end ProtocolCheck.Prefix
