import Theseus.Library.Mini.ClientObserve

/-! Sequence read-only observations in either permitted order. The
source expressions use member reads and address formation, so there is
no extra interleaved scalar or nested call schedule at the binary root. -/
noncomputable section
namespace Theseus.Library.Mini.Caller.Observation
open Logic Logic.Indexed Iris Iris.BI RollbackTrace
local bi (IProp CppGF)

variable {c : Views} {s : Site} {q : State} {b : Budget} {base : Memory}
  {p : Program} {l r : Expr} {x y z : Value} {n d : Nat} {i : Info} {op pos : String}

theorem combine {m : Memory} {k : Code} {vs : Stack} {rev : Bool}
    (same : ∀ a b, x = .ptr a → y = .ptr b → a = b)
    (compute : binaryOp m i.ty op (operands rev x y).1 (operands rev x y).2 = .ok (m,z)) :
    To p (.live (.binary i op rev :: k) (x::y::vs) m) (.live k (z::vs) m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro t step
  cases step with
  | applyBinary result =>
    have eq := binary_iff.mp result
    cases rev <;> simp [applyBinary,operands] at eq compute <;> rw [compute] at eq <;>
      rw [← eq] <;> exact .refl
  | onePastEq _ _ h =>
    have eq := Memory.unspecifiedEq_iff.mpr h
    have ab := same _ _ rfl rfl
    rw [ab] at eq
    unfold Memory.unspecifiedEq at eq
    split at eq
    · rename_i x _ y _ h k
      cases (Option.some.inj (h.symm.trans k))
      simp at eq
    · contradiction

theorem binary
    (left : Observation p c s q b base l x n) (right : Observation p c s q b base r y d)
    (ordinary : binaryCode i op l r = [.eval l,.eval r,.binary i op false])
    (flat : callTree? (.binary i op l r) = none)
    (scalar : Scalar.region? p i op l r = none)
    (same : ∀ a b, x = .ptr a → y = .ptr b → a = b)
    (compute : ∀ m, binaryOp m i.ty op x y = .ok (m,z)) :
    Observation p c s q b base (.binary i op l r) z (n+d) := by
  intro γ m t k vs R w Φ after live plan ord room next
  apply wp_next
  intro u hu
  simp only [observe,List.append_nil]
  cases hu with
  | binary schedule =>
    rw [← plan_iff.mp schedule, ordinary]
    apply left after live plan (k := .eval r :: .binary i op false :: k) ord (by omega)
    intro mid live' plan' h
    apply right (after.trans h) live' plan' (k := .binary i op false :: k) ord (by have := h.size; omega)
    intro out valid fresh step
    exact To.wp (combine (fun a b u v => (same b a v u).symm) (compute out))
      (next out valid fresh (h.trans step))
  | rightFirst =>
    apply right after live plan (k := .eval l :: .binary i op true :: k) ord (by omega)
    intro mid live' plan' h
    apply left (after.trans h) live' plan' (k := .binary i op true :: k) ord (by have := h.size; omega)
    intro out valid fresh step
    exact To.wp (combine same (compute out))
      (next out valid fresh (Nat.add_comm d n ▸ h.trans step))
  | interleave _ ht _ | nestedOrder _ ht _ _ _ => rw [flat] at ht; contradiction
  | scalarOrder _ reg _ =>
    have eq := Scalar.region_iff.mpr reg
    rw [scalar] at eq
    contradiction

theorem either
    (left : Observation p c s q b base l (.num 0) n)
    (right : Observation p c s q b base r (.num 0) d) :
    Observation p c s q b base (Caller.either pos l r) (.num 0) (n+d) := by
  intro γ m t k vs R w Φ after live plan ord room next
  refine To.wp (t := .live (.eval l :: .choose (value .bool pos) [.push (.num 1)] [.eval r] :: k)
    vs m) (Segment.one rfl rfl) ?_
  apply left after live plan (k := .choose (value .bool pos) [.push (.num 1)] [.eval r] :: k) ord (by omega)
  intro mid live' plan' h
  refine To.wp (t := .live (.eval r :: k) vs mid) (Segment.one rfl rfl) ?_
  apply right (after.trans h) live' plan' (by exact ord) (by have := h.size; omega)
  intro out valid fresh step
  exact next out valid fresh (h.trans step)

theorem number {n : Int} (fit : Fits n) :
    Observation p c s q b base (lit pos n) (.num n) 0 :=
  pure (fun _ => literal fit)

theorem fromLocal {id : String} {ty : Ty} {a : Addr} {blk : Block} {g : Nat}
    (name : base.lookup id = .ok (.loc a)) (slot : Slot base a blk g ty .live x)
    (readable : x ≠ .uninit) : Observation p c s q b base (load ty id pos) x 0 := by
  apply pure
  intro m cost step
  refine Indexed.eval_read (Eval.var ?_) (slot.transport
    (step.same _ (Array.getElem?_eq_some_iff.mp slot.present).choose (fun h => h))
    (step.runtime slot.runtime)) readable
  simpa only [Memory.lookup,step.scopes] using name

theorem eqInt {u : Int} (m : Memory) :
    binaryOp m .bool "!=" (.num u) (.num u) = .ok (m,.num 0) := by
  change (do return (m,← comparison "!=" u u)) = _
  simp [comparison,boolean]; rfl

theorem eqPtr {a : Addr} (m : Memory) :
    binaryOp m .bool "!=" (.ptr a) (.ptr a) = .ok (m,.num 0) := by
  have eq : m.relative a a = some (a.index,a.index) := by simp [Memory.relative]
  have same : binaryValue m .bool "!=" (.ptr a) (.ptr a) = .ok (.num 0) := by
    simp [binaryValue,eq,comparison,boolean]
  change (do return (m,← binaryValue m .bool "!=" (.ptr a) (.ptr a))) = _
  rw [same]; rfl

theorem plus {u v : Int} (fit : Fits (u+v)) (m : Memory) :
    binaryOp m .int "+" (.num u) (.num v) = .ok (m,.num (u+v)) := by
  change (do return (m,← arithmetic .int (u+v))) = _
  rw [arithmetic_int fit]; rfl

theorem mul {u v : Int} (fit : Fits (u*v)) (m : Memory) :
    binaryOp m .int "*" (.num u) (.num v) = .ok (m,.num (u*v)) := by
  change (do return (m,← arithmetic .int (u*v))) = _
  rw [arithmetic_int fit]; rfl

end Theseus.Library.Mini.Caller.Observation
