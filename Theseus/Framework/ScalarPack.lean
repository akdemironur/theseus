import Theseus.Framework.ScalarCall

/-! Role assignment for a read-only integer call. The extra coordinates have
    distinct positions even when their values coincide. A role permutation
    describes source order, independent of the dynamic evaluation order. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

abbrev Extras (n : Nat) := Fin n → Int

/-- Use an existing proof through a different parameter representation.
    The caller must imply the original domain and keep the result. -/
theorem Contract.reindex {α β : Type} {p : Program} {name : String}
    {l : Layout α} {D : List Int → α → Prop} {cost} {R : List Int → α → Int}
    (proved : Contract p name l D cost R)
    (encode : β → α) {D' : List Int → β → Prop} {R' : List Int → β → Int}
    (valid : ∀ ys x, D' ys x → D ys (encode x))
    (same : ∀ ys x, D' ys x → R ys (encode x) = R' ys x) :
    Contract p name (fun a n x => l a n (encode x)) D' cost R' := by
  intro c x ok
  rw [← same _ _ ok]
  exact proved c (encode x) (valid _ _ ok)

namespace Pack

inductive Role (n : Nat) where
  | base
  | length
  | arg (i : Fin n)
  deriving DecidableEq, Repr

variable {p : Program} {n : Nat} (d : Definition p) (q : List (Role n))

def Role.operand (a : Addr) (len : Nat) (x : Extras n) : Role n → Operand
  | .base => .ptr a
  | .length => .int len
  | .arg i => .int (x i)

def Role.value (a : Addr) (len : Nat) (x : Extras n) : Role n → Value
  | .base => .ptr a
  | .length => .num len
  | .arg i => .num (x i)

def layout : Layout (Extras n) :=
  layoutOf d fun a len x => q.map (Role.operand a len x)

private def formal (r : Role n × Nat) : Param :=
  ⟨(d.fn.params[r.2]?.map Param.id).getD "", match r.1 with
    | .base => .ptr .int
    | _ => .int, false⟩

/-- Check only the binding, once, independently of all actual inputs.
    The body proof still has to establish the meaning of every scalar. -/
abbrev Valid : Prop :=
  q.Perm (.base :: .length :: (List.finRange n).map Role.arg) ∧
  d.fn.params = q.zipIdx.map (formal d) ∧
  d.fn.params.head?.map Param.id ≠ some "this" ∧
  (d.fn.params.map Param.id).Nodup ∧ d.fn.result = .int ∧ isVirtual d.key = false

theorem params (ok : Valid d q) (a : Addr) (len : Nat) (x : Extras n) :
    d.fn.params = (layout d q a len x).map Arg.param := by
  refine ok.2.1.trans ?_
  simp only [layout, layoutOf, List.zipIdx_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨r,i⟩ _
  cases r <;> rfl

theorem values (a : Addr) (len : Nat) (x : Extras n) :
    (layout d q a len x).map Arg.value = q.map (Role.value a len x) := by
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 q]
  simp only [layout, layoutOf, List.zipIdx_map, List.map_map]
  apply List.map_congr_left
  rintro ⟨r,i⟩ _
  cases r <;> rfl

/-- Check arity and receiver once. Each body VC keeps the exact selected
    function, input view and amount of room, starting with n + 2 slots. -/
theorem implement (ok : Valid d q) {D : List Int → Extras n → Prop} {cost}
    {R : List Int → Extras n → Int}
    (body : ∀ c : View, ∀ x, D c.xs x →
      c.caller.blocks.size + cost c.xs.length ≤ 2^31 →
      n + 2 ≤ cost c.xs.length ∧ Fits (R c.xs x) ∧
      Body p c (layout d q c.base c.xs.length x) (cost c.xs.length) (R c.xs x) d.fn.body) :
    Contract p d.key (layout d q) D cost R := by
  have ⟨perm,_,plain,_,ret,direct⟩ := ok
  apply Scalar.implement d ret direct
  intro c x valid room
  obtain ⟨enough,rest⟩ := body c x valid room
  have eq := params d q ok c.base c.xs.length x
  refine ⟨eq,?_,?_,rest⟩
  · rwa [eq,List.head?_map,Option.map_map] at plain
  · have size : q.length = n + 2 := by simpa using perm.length_eq
    simpa only [layout,layoutOf,List.length_map,List.length_zipIdx,size] using enough

/-- Role-wise argument observations supply the unchanged all-orders and
    indexed call rules. No disequality of argument values is required. -/
theorem premises {a : Addr} {len : Nat} {x : Extras n} {m : Memory}
    (expr : Role n → Expr)
    (reads : ∀ r, Eval p (expr r) m (Role.value a len x r) m) :
    List.Forall₂ (fun e v => Eval p e m v m) (q.map expr)
      ((layout d q a len x).map Arg.value) := by
  rw [values]
  induction q with
  | nil => exact .nil
  | cons r _ ih => exact .cons (reads r) ih

/-- Binding by value alone does not bound arbitrary mathematical integers.
    When actual scalar values satisfy the ABI bounds, each coordinate does. -/
def FitsInput (len : Nat) (x : Extras n) : Prop := Fits len ∧ ∀ i, Fits (x i)

theorem bounds (ok : Valid d q) (a : Addr) (len : Nat) (x : Extras n) :
    (∀ v, Value.num v ∈ (layout d q a len x).map Arg.value → Fits v) ↔ FitsInput len x := by
  rw [values]
  constructor
  · intro admissible
    refine ⟨admissible _ (List.mem_map.mpr ⟨.length,ok.1.mem_iff.mpr (by simp),rfl⟩),?_⟩
    intro i
    exact admissible _ (List.mem_map.mpr ⟨.arg i,ok.1.mem_iff.mpr (by simp [List.mem_finRange]),rfl⟩)
  · intro h v mem
    obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
    cases r with
    | base => cases eq
    | length => cases eq; exact h.1
    | arg i => cases eq; exact h.2 i

end Pack
end Theseus.Framework.Buffer.Scalar
