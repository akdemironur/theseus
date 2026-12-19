import Theseus.Library.Mini.HistoryScript

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library Theseus.Library.Mini
open Iris Iris.BI
local bi (IProp CppGF)

variable {v : Mini.View} {pv : PlanView} {p : Program} {borrow : Append.SourceView}
  {s : Site} {m out : Memory} {q u : Mini.State} {b c : Budget} {k : Code} {vs : Stack}
  {w : Word} {Φ : Post} {R : Assertion} {γ : GName}

-- Arbitrarily many clear, capacity and size observations, copy and
-- move reservations, each protected by an independent exception handler.
example {xs : List History.Line} (spec : History.Spec p v pv borrow)
    (ready : History.Ready v pv s m q b) (name : m.lookup s.id = .ok (.loc s.loc))
    (valid : ∀ l ∈ xs, l.valid) (phase : Object.Ordinary k) (free : History.Free m k)
    (space : m.blocks.size + History.slots q.size xs.length ≤ 2^31)
    (next : ∀ out u c rs, History.Ready v pv s out u c →
      History.Trace s m q b (xs.map History.Line.op) out u c rs → rs.length = xs.length →
      (∀ j, m.blocks.size ≤ j → j < out.blocks.size → ¬u.dynamic j → out.blocks[j]? = some none) →
      heap γ out ∗ usingPlan v pv γ s u c ∗ R ⊢ wp p (.live k vs out) (w ++ History.events rs) Φ) :
    heap γ m ∗ usingPlan v pv γ s q b ∗ R ⊢
      wp p (.live (History.code (xs.map (History.Line.call s.id)) k) vs m) w Φ := by
  apply History.sequence spec ready (History.script ready.vector name valid)
    phase free (by simpa only [List.length_map] using space) w Φ
  intro exit out word
  unfold History.result
  iintro ⟨H,⟨%u,%c,%rs,%facts,V⟩,F⟩
  obtain ⟨rfl,rfl,active,trace⟩ := facts
  simp only [resume]
  iapply next out u c rs active trace (trace.length.trans (List.length_map _))
    (fun j => trace.no_leak (j := j)) $$ [$H $V $F]

-- Caught failures preserve both identity and value.
example {op code word i x} (saved : q.Borrow i x)
    (h : History.Trace s m q b [op] out u c [History.fail code word]) :
    u.Borrow i x ∧ u.cap = q.cap ∧ u.contents = q.contents := by
  rw [h.rollback.1]
  exact ⟨saved,rfl,rfl⟩

-- Wrong-plan insertion belongs to the distinct mismatch contract.
example {op word} : ¬History.Trace s m q b [op] out u c [History.fail 74 word] := by
  intro h
  have := h.rollback.2
  omega

-- A second clear produces no spurious destructor entry.
example {rs} (h : History.Trace s m q b [.clear,.clear] out u c rs) :
    History.events rs = releases q.items ∧ u.items = [] := by
  cases h with
  | cons first _ _ rest =>
    cases first <;> try contradiction
    cases rest with
    | cons second _ _ done =>
      cases second <;> try contradiction
      cases done
      simp [History.events,History.ok,State.cleared,releases]
