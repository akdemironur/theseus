import Theseus.Library.Mini.ClientPair

/-! A read-only expression can consume private stack slots. Its result
and the earlier cells are stable across either evaluation order of a
binary expression. Thread the caller's vector and budget throughout. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

abbrev Quiet (m out : Memory) (n : Nat) := Changes m out n (fun _ => False)

def Observation (p : Program) (c : Views) (s : Site) (q : State) (b : Budget)
    (base : Memory) (e : Expr) (x : Value) (n : Nat) :=
  ∀ {γ m i k vs R w Φ}, Quiet base m i → c.v.live s q m → c.pv.live q.plan m →
    Object.Ordinary k → m.blocks.size+n ≤ 2^31 →
    (∀ out, c.v.live s q out → c.pv.live q.plan out → Quiet m out n →
      iprop(heap γ out ∗ usingPlan c.v c.pv γ s q b ∗ R ⊢ wp p (.live k (x::vs) out) w Φ)) →
    iprop(heap γ m ∗ usingPlan c.v c.pv γ s q b ∗ R ⊢
      wp p (.live (.eval e :: k) vs m) w Φ)

namespace Observation
variable {c : Views} {s : Site} {q : State} {b : Budget} {base : Memory}
  {p : Program} {e : Expr} {x : Value} {n : Nat} {id pos idx : String} {j : Nat} {item : Item}

theorem pure (eval : ∀ {m cost}, Quiet base m cost → Eval p e m x m) :
    Observation p c s q b base e x 0 := by
  intro γ m i k vs R w Φ after live plan _ _ next
  exact (eval after k vs).wp (next m live plan (.refl m _))

theorem read (h : ∀ {γ m i k vs}, Quiet base m i → c.v.live s q m → Object.Ordinary k →
    m.blocks.size+n ≤ 2^31 → Read γ p c.v s q m e x n k vs) :
    Observation p c s q b base e x n := by
  intro γ m i k vs R w Φ after live plan ord room next
  unfold usingPlan
  iintro ⟨W,⟨V,B⟩,F⟩
  iapply Read.use (γ := γ) (k := k) (vs := vs) (R := iprop(c.pv.own γ q.plan b ∗ R))
    (h after live ord room) (fun out current step => by
      iintro ⟨W,V,B,F⟩
      have gain := c.pv.extend plan (fun j lt _ => step.same j lt id) (c.v.runtime current)
      have tail := next out current gain step
      unfold usingPlan at tail
      iapply tail $$ [$W $V $B $F]) $$ [$W $V $B $F]

theorem counter (spec : Spec p c) (name : base.lookup id = .ok (.loc q.plan.loc)) :
    Observation p c s q b base (count id pos) (.num b.destroyed) 0 := by
  intro γ m i k vs R w Φ after live plan _ _ next
  have ref : Eval p (variableAt planTy id pos) m (.loc q.plan.loc) m := by
    apply Eval.var; simpa only [Memory.lookup,after.scopes] using name
  have inspect := spec.counters.read (γ := γ) (b := b) (i := value .int pos) (j := place .int pos) plan ref
  have last := next m live plan (.refl m _)
  unfold usingPlan at *
  iintro ⟨W,⟨V,B⟩,F⟩
  ihave %eval := inspect $$ [$W $B]
  unfold count
  iapply (eval k vs).wp last $$ [$W $V $B $F]

theorem constant_self {m : Memory} {cost : Nat} (after : Quiet base m cost)
    (live : c.v.live s q m) (name : base.lookup id = .ok (.loc s.loc)) :
    Eval p (constant id pos) m (.ptr s.loc) m := by
  refine View.receiver (v := c.v) live (Eval.var ?_)
  simpa only [Memory.lookup,after.scopes] using name

theorem atIndex (spec : Spec p c) (name : base.lookup id = .ok (.loc s.loc))
    (view : q.Borrow j item) (fits : Fits j) :
    Observation p c s q b base (Caller.atIndex id pos idx j) (.loc item.loc) 2 :=
  read (fun step live ord room => spec.observe.readAt live
    (constant_self (c := c) step live name) ord view (literal fits) room)

theorem field (spec : Spec p c) (name : base.lookup id = .ok (.loc s.loc))
    (view : q.Borrow j item) (fits : Fits j) :
    Observation p c s q b base (readValue id pos idx j) (.num item.value) 2 :=
  read (fun step live ord room => spec.observe.readValue live
    (constant_self (c := c) step live name) ord view (literal fits) room)

theorem address {addr : String} (spec : Spec p c) (name : base.lookup id = .ok (.loc s.loc))
    (view : q.Borrow 0 item) :
    Observation p c s q b base (readAddress id addr pos idx) (.ptr item.loc) 2 :=
  read (fun step live ord room => spec.observe.readAddress live
    (constant_self (c := c) step live name) ord view (literal (by unfold Fits; decide)) room)

theorem size (spec : Spec p c) (name : base.lookup id = .ok (.loc s.loc)) :
    Observation p c s q b base (getter id sizeName pos) (.num q.size) 1 :=
  read (fun step live ord room => spec.observe.readSize live
    (constant_self (c := c) step live name) ord room)

theorem capacity (spec : Spec p c) (name : base.lookup id = .ok (.loc s.loc)) :
    Observation p c s q b base (getter id capacityName pos) (.num q.cap) 1 :=
  read (fun step live ord room => spec.observe.readCapacity live
    (constant_self (c := c) step live name) ord room)

end Observation
end Theseus.Library.Mini.Caller
