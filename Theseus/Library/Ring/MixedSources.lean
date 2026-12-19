import Theseus.Library.Ring.MixedHistory

/-! An operand is chosen per occurrence of a push. Repeated values
can come from different lvalues or a mixture of lvalues and temporaries.
Loans from the frame are returned before the next call. -/
noncomputable section
namespace Theseus.Library.Ring.Client.Mixed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure Command where
  pos : String
  op : Op
  argument : Option String := none

namespace Command

def pick (t : Command) : Sources := fun y =>
  match t.op with
  | .push x => if y = x then t.argument else none
  | _ => none

def emit (t : Command) := code t.pick t.pos t.op

def Allowed (t : Command) (n : Nat) (γ : GName) (R : Assertion) (m : Memory) :=
  admissible t.op ∧ sources t.pick n γ R m

variable {t : Command} {n g : Nat} {γ : GName} {R : Assertion} {m out : Memory}
  {x : Int} {id pos : String} {d : Addr} {op : Op}

theorem named (fit : Fits x) (lookup : m.lookup id = .ok (.loc d))
    (away : (fresh n).site.outside d)
    (loan : R ⊢ integer γ d g x ∗ (integer γ d g x -∗ R)) :
    Allowed ⟨pos,.push x,some id⟩ n γ R m := by
  refine ⟨fit,?_⟩
  intro y name selected
  simp [pick] at selected
  obtain ⟨rfl,rfl⟩ := selected
  exact ⟨d,g,lookup,away,loan⟩

theorem direct (fit : admissible op) : Allowed ⟨pos,op,none⟩ n γ R m := by
  refine ⟨fit,?_⟩
  intro y name selected
  cases op <;> simp [pick] at selected

theorem Allowed.scopes (h : t.Allowed n γ R m) (same : out.scopes = m.scopes) :
    t.Allowed n γ R out := by
  refine ⟨h.1,?_⟩
  intro x id selected
  obtain ⟨d,g,lookup,rest⟩ := h.2 x id selected
  exact ⟨d,g,by simpa only [Memory.lookup,same] using lookup,rest⟩

end Command

def slots (n : Nat) : List Int → List Command → Nat
  | _, [] => 0
  | xs, t :: ts => cost t.pick n xs t.op + slots n (advance n xs t.op) ts

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n : Nat} {k : Code} {vs : Stack} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {xs ys : List Int} {ts : List Command}

theorem ordinary (phase : Object.Ordinary k) :
    Object.Ordinary (ts.flatMap Command.emit ++ k) := by
  induction ts with
  | nil => exact phase
  | cons t ts ih =>
    rw [List.flatMap_cons,List.append_assoc]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Command.emit] using
      ordinaryCode t.pick t.pos [t.op] ih

theorem sequence (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true)
    (args : ∀ t ∈ ts, Command.Allowed t n γ R m)
    (legal : Model.Trace (Model.Law n) xs (ts.map Command.op) ys)
    (held : A.held (fresh n) m) (live : V.live (fresh n).site n m)
    (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc)) (phase : Object.Ordinary k)
    (room : m.blocks.size + slots n xs ts ≤ 2^31)
    (next : ∀ out h, V.live (fresh n).site n out → A.held (fresh n) out →
      Changes m out (slots n xs ts) (fun _ => True) →
      iprop(heap γ out ∗ V.own (fresh n).site n γ ys ∗ R ⊢
        wp p (.live k ((ts.map Command.op).foldl record vs) out) h Φ)) :
    heap γ m ∗ V.own (fresh n).site n γ xs ∗ R ⊢
      wp p (.live (ts.flatMap Command.emit ++ k) vs m) hist Φ := by
  induction ts generalizing m xs vs hist with
  | nil =>
    cases legal
    exact next m hist live held (Changes.refl _ _)
  | cons t ts ih =>
    cases legal with
    | cons law rest =>
      rw [List.flatMap_cons,List.append_assoc]
      simp only [slots,advance_eq law] at room next
      have supplied := args t List.mem_cons_self
      refine invoke api recover method t.pos supplied.2 supplied.1 law held live name
        (ordinary (ts := ts) phase) (by omega) ?_
      intro after h step
      have held' := A.changed held step
      have live' := recover held' (step.range (V.range live)) (V.capacity live).1 (V.capacity live).2
      have used := step.size
      exact ih (fun u mem => (args u (List.mem_cons_of_mem _ mem)).scopes step.scopes)
        rest held' live' (by simpa only [Memory.lookup,step.scopes] using name) (by omega)
        (fun out ev active attached change => next out ev active attached (step.trans change))

end Theseus.Library.Ring.Client.Mixed
