import Theseus.Library.Ring.Mixed

/-! Operational composition for every legal, budgeted mixed history.
An optional lvalue source for a value requires a separate cell loan.
The default source materializes an int temporary. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Mixed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n : Nat} {k : Code} {vs : Stack} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {xs ys : List Int} {op : Op} {ops : List Op} {pick : Sources}

def admissible : Op → Prop
  | .push x => Fits x
  | _ => True

theorem invoke (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (pos : String)
    (args : sources pick n γ R m) (fit : admissible op)
    (law : Model.Law n xs op ys) (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc)) (phase : Object.Ordinary k)
    (room : m.blocks.size + cost pick n xs op ≤ 2^31)
    (next : ∀ out h, Changes m out (cost pick n xs op) (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ ys ∗ R ⊢
        wp p (.live k (record vs op) out) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (code pick pos op ++ k) vs m) hist Φ := by
  cases law with
  | push => exact insert api.toOperations recover pos args fit held live name phase room next
  | pop =>
    exact takeFirst api.toOperations pos γ m k vs live name phase room hist Φ R
      (fun out ev _ => next out (hist ++ ev))
  | front =>
    exact inspectEnd .front (api.borrow .front) pos rfl γ m k vs live name phase room hist Φ R
      (fun out ev _ => next out (hist ++ ev))
  | back last =>
    rw [List.getLast?_eq_getElem?] at last
    exact inspectEnd .back (api.borrow .back) pos last γ m k vs live name phase room hist Φ R
      (fun out ev _ => next out (hist ++ ev))
  | counts => exact readCounts api.toOperations pos queries live name phase room next
  | iterate => exact Scan.execute api.toIterators recover method pos phase held live name room next

theorem history (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (pos : String)
    (args : sources pick n γ R m) (fit : ∀ op ∈ ops, admissible op)
    (legal : Model.Trace (Model.Law n) xs ops ys)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc)) (phase : Object.Ordinary k)
    (room : m.blocks.size + budget pick n xs ops ≤ 2^31)
    (next : ∀ out h, V.live (fresh n).site n out → A.held (fresh n) out →
      Changes m out (budget pick n xs ops) (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ ys ∗ R ⊢
        wp p (.live k (ops.foldl record vs) out) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (ops.flatMap (code pick pos) ++ k) vs m) hist Φ := by
  induction legal generalizing m vs hist with
  | nil => exact next m hist live held (Changes.refl _ _)
  | @cons xs op mid ops ys law _ ih =>
    rw [List.flatMap_cons,List.append_assoc]
    simp only [budget,advance_eq law] at room next
    refine invoke api recover method pos args (fit op (by simp)) law held live name
      (ordinaryCode pick pos ops phase) (by omega) ?_
    intro after h step
    have args' : sources pick n γ R after := by
      intro x id selected
      obtain ⟨d,g,lookup,rest⟩ := args x id selected
      exact ⟨d,g,by simpa only [Memory.lookup,step.scopes] using lookup,rest⟩
    have held' := A.changed held step
    have live' := recover held' (step.range (V.range live)) (V.capacity live).1 (V.capacity live).2
    have used := step.size
    exact ih args' (fun op mem => fit op (by simp [mem])) held' live'
      (by simpa only [Memory.lookup,step.scopes] using name) (by omega)
      (fun out ev active attached change => next out ev active attached (step.trans change))

theorem literalSources : sources (fun _ => none) n γ R m := by
  intro x id selected
  cases selected

theorem reuse :
    let ops : List Op := [.push 10,.push 20,.iterate [20],.pop 20,.counts 0 1,.push 30,.front 30,.back 30]
    Model.Trace (Model.Law 1) [] ops [30] ∧
    budget (fun _ => none) 1 [] ops = 135 ∧
    ops.foldl record [] = [.num 30,.num 30,.num 1,.num 0,.num 0,.num 1,.num 20] := by
  refine ⟨.cons .push (.cons .push (.cons .iterate (.cons .pop (.cons .counts (.cons .push
    (.cons .front (.cons (.back rfl) .nil))))))),?_,rfl⟩
  decide

end Theseus.Library.Ring.Client.Mixed
