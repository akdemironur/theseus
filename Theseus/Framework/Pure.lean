import Theseus.Framework.Integral

/-!
A small, optional, pure certificate vocabulary. Linear atoms denote
`0 ≤ a*x + b*y + c*z + d`. The store of premises is immutable except for
the one new fact introduced in each branch. The opposite branch uses the
integer complement, including its minus one. All references are positional.

The second calculus proves equality of residues, never equality of signed
values. Only explicit unsigned reductions are erasable, and only at a
divisor of their width. Reconstruct signed results via `Width.prove` after
separately proving representability. Neither language can name a theorem,
a C++ effect, or a partial subtraction on natural numbers. There is no
external oracle, trust in the producer or implicit fallback on failure.
-/
namespace Theseus.Framework.Pure

structure Env where
  x : Int
  y : Int
  z : Int

structure Affine where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Affine

def const (k : Int) : Affine := ⟨0,0,0,k⟩
def plus (f g : Affine) : Affine := ⟨f.a+g.a,f.b+g.b,f.c+g.c,f.d+g.d⟩
def scale (k : Int) (f : Affine) : Affine := ⟨k*f.a,k*f.b,k*f.c,k*f.d⟩
def opposite (f : Affine) : Affine := ⟨-f.a,-f.b,-f.c,-f.d-1⟩

def eval (f : Affine) (v : Env) : Int := f.a*v.x + f.b*v.y + f.c*v.z + f.d
def Holds (v : Env) (f : Affine) : Prop := 0 ≤ f.eval v

theorem eval_const (k : Int) (v : Env) : (const k).eval v = k := by
  simp [eval,const]

theorem eval_plus (f g : Affine) (v : Env) :
    (f.plus g).eval v = f.eval v + g.eval v := by
  simp only [eval,plus,Int.add_mul]
  omega

theorem eval_scale (k : Int) (f : Affine) (v : Env) :
    (scale k f).eval v = k * f.eval v := by
  simp only [eval,scale,Int.mul_add,Int.mul_assoc]

theorem other {f : Affine} {v : Env} (no : ¬ Holds v f) : Holds v f.opposite := by
  simp only [Holds, eval, opposite, Int.neg_mul] at *
  omega

end Affine

def Valid (v : Env) (Γ : List Affine) := ∀ f ∈ Γ, Affine.Holds v f

theorem Valid.cons {v : Env} {Γ : List Affine} {f : Affine}
    (h : Valid v Γ) (new : Affine.Holds v f) : Valid v (f :: Γ) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl | old
  · exact new
  · exact h _ old

inductive Linear where
  | cite (index : Nat)
  | slack (k : Int)
  | add (left right : Linear)
  | mul (k : Int) (child : Linear)
  | branch (atom : Affine) (yes no : Linear)
  | close (goal : Affine) (contradiction : Linear)
  | missing
  deriving DecidableEq, Repr

namespace Linear

def cost : Linear → Nat
  | .add l r | .branch _ l r => 1 + cost l + cost r
  | .mul _ t | .close _ t => 1 + cost t
  | _ => 1

/-- A branch must supply both proofs of the same result even if one branch
is impossible. Only the exact constant inequality `0 ≤ -1` closes it.
Zero or unit weights and empty padding do not represent cited evidence. -/
def run (Γ : List Affine) : Linear → Option Affine
  | .cite i => Γ[i]?
  | .slack k => if 0 < k then some (.const k) else none
  | .add l r =>
    match run Γ l, run Γ r with
    | some x, some y =>
      if x = .const 0 ∨ y = .const 0 then none else some (x.plus y)
    | _, _ => none
  | .mul k t =>
    match run Γ t with
    | some x => if 1 < k then some (.scale k x) else none
    | none => none
  | .branch atom l r =>
    match run (atom :: Γ) l, run (atom.opposite :: Γ) r with
    | some x, some y => if x = y then some x else none
    | _, _ => none
  | .close goal t =>
    if run Γ t = some (.const (-1)) then some goal else none
  | .missing => none

private theorem correct {v : Env} {Γ : List Affine} {goal : Affine} {t : Linear}
    (ctx : Valid v Γ) (ok : t.run Γ = some goal) : Affine.Holds v goal := by
  induction t generalizing Γ goal with
  | cite i =>
    exact ctx _ (List.mem_of_getElem? ok)
  | slack k =>
    simp only [run] at ok
    split at ok
    · cases ok
      rw [Affine.Holds, Affine.eval_const]
      omega
    · contradiction
  | add l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y lOk rOk
      split at ok
      · contradiction
      · cases ok
        rw [Affine.Holds, Affine.eval_plus]
        exact Int.add_nonneg (il ctx lOk) (ir ctx rOk)
    · contradiction
  | mul k t ih =>
    simp only [run] at ok
    split at ok
    · rename_i x child
      split at ok
      · cases ok
        rw [Affine.Holds, Affine.eval_scale]
        exact Int.mul_nonneg (by omega) (ih ctx child)
      · contradiction
    · contradiction
  | branch f l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y lOk rOk
      split at ok
      · rename_i same
        cases same
        cases ok
        by_cases p : Affine.Holds v f
        · exact il (ctx.cons p) lOk
        · exact ir (ctx.cons (Affine.other p)) rOk
      · contradiction
    · contradiction
  | close target t ih =>
    simp only [run] at ok
    split at ok
    · rename_i absurd
      have bad := ih ctx absurd
      rw [Affine.Holds, Affine.eval_const] at bad
      omega
    · contradiction
  | missing => contradiction

def check (Γ : List Affine) (goal : Affine) (t : Linear) : Bool :=
  decide (Γ.length ≤ 64) && decide (cost t ≤ 64) && decide (run Γ t = some goal)

theorem replay {v : Env} {Γ : List Affine} {goal : Affine} {t : Linear}
    (ctx : Valid v Γ) (ok : check Γ goal t = true) : Affine.Holds v goal :=
  correct ctx (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)

end Linear

inductive Bits where
  | w32 | w64
  deriving DecidableEq, Repr

def Bits.modulus : Bits → Int
  | .w32 => Integral.Width.u32.modulus
  | .w64 => Integral.Width.u64.modulus

inductive Term where
  | x | y | z
  | lit (n : Int)
  | plus (l r : Term)
  | minus (l r : Term)
  | wrap (w : Bits) (e : Term)
  deriving DecidableEq, Repr

def Term.eval (v : Env) : Term → Int
  | .x => v.x
  | .y => v.y
  | .z => v.z
  | .lit n => n
  | .plus l r => eval v l + eval v r
  | .minus l r => eval v l - eval v r
  | .wrap w e => eval v e % w.modulus

def Term.nodes : Term → Nat
  | .plus l r | .minus l r => 1 + nodes l + nodes r
  | .wrap _ e => 1 + nodes e
  | _ => 1

abbrev Edge := Term × Term

def Equalities (v : Env) (Γ : List Edge) :=
  ∀ e ∈ Γ, e.1.eval v = e.2.eval v

def Congruent (w : Bits) (v : Env) (e : Edge) : Prop :=
  e.1.eval v % w.modulus = e.2.eval v % w.modulus

inductive Modular where
  | same (e : Term)
  | rewrite (i : Nat)
  | literal (a b : Int)
  | reduce (w : Bits) (e : Term)
  | add (l r : Modular)
  | sub (l r : Modular)
  | chain (l r : Modular)
  | missing
  deriving DecidableEq, Repr

namespace Modular

def cost : Modular → Nat
  | .add l r | .sub l r | .chain l r => 1 + cost l + cost r
  | _ => 1

def run (w : Bits) (Γ : List Edge) : Modular → Option Edge
  | .same e => some (e,e)
  | .rewrite i => Γ[i]?
  | .literal a b =>
    if a % w.modulus = b % w.modulus then some (.lit a,.lit b) else none
  | .reduce d e =>
    if w.modulus ∣ d.modulus then some (.wrap d e,e) else none
  | .add l r =>
    match run w Γ l, run w Γ r with
    | some x, some y => some (.plus x.1 y.1, .plus x.2 y.2)
    | _, _ => none
  | .sub l r =>
    match run w Γ l, run w Γ r with
    | some x, some y => some (.minus x.1 y.1, .minus x.2 y.2)
    | _, _ => none
  | .chain l r =>
    match run w Γ l, run w Γ r with
    | some x, some y => if x.2 = y.1 ∧ x.1 ≠ x.2 ∧ y.1 ≠ y.2 then some (x.1,y.2) else none
    | _, _ => none
  | .missing => none

private theorem correct {w : Bits} {v : Env} {Γ : List Edge} {goal : Edge} {t : Modular}
    (ctx : Equalities v Γ) (ok : t.run w Γ = some goal) : Congruent w v goal := by
  induction t generalizing goal with
  | same e =>
    simp only [run] at ok
    cases ok
    rfl
  | rewrite i =>
    exact congrArg (· % w.modulus) (ctx _ (List.mem_of_getElem? ok))
  | literal a b =>
    simp only [run] at ok
    split at ok
    · rename_i same
      cases ok
      exact same
    · contradiction
  | reduce d e =>
    simp only [run] at ok
    split at ok
    · rename_i dvd
      cases ok
      exact Int.emod_emod_of_dvd _ dvd
    · contradiction
  | add l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y lOk rOk
      cases ok
      have left := il lOk
      have right := ir rOk
      simp only [Congruent, Term.eval] at *
      rw [Int.add_emod, left, right, ← Int.add_emod]
    · contradiction
  | sub l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y lOk rOk
      cases ok
      have left := il lOk
      have right := ir rOk
      simp only [Congruent, Term.eval] at *
      rw [Int.sub_emod, left, right, ← Int.sub_emod]
    · contradiction
  | chain l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y lOk rOk
      split at ok
      · rename_i same
        cases ok
        have left := il lOk
        have right := ir rOk
        unfold Congruent at left right
        rw [same.1] at left
        exact left.trans right
      · contradiction
    · contradiction
  | missing => contradiction

/-- Charge the atoms actually used, including intermediate terms later
removed by transitivity. A congruence introduces two new operators. -/
def payload (Γ : List Edge) : Modular → Nat
  | .same e => 2*e.nodes
  | .rewrite i => match Γ[i]? with
    | some (lhs,rhs) => lhs.nodes + rhs.nodes
    | none => 0
  | .literal _ _ => 2
  | .reduce _ e => 2*e.nodes + 1
  | .add l r | .sub l r => 2 + payload Γ l + payload Γ r
  | .chain l r => payload Γ l + payload Γ r
  | .missing => 0

def check (w : Bits) (Γ : List Edge) (goal : Edge) (t : Modular) : Bool :=
  decide (Γ.length ≤ 64) && decide (cost t ≤ 64) &&
  decide (goal.1.nodes + goal.2.nodes ≤ 128) && decide (payload Γ t ≤ 128) &&
  decide (run w Γ t = some goal)

theorem replay {w : Bits} {v : Env} {Γ : List Edge} {goal : Edge} {t : Modular}
    (ctx : Equalities v Γ) (ok : check w Γ goal t = true) : Congruent w v goal :=
  correct ctx (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)

end Modular

end Theseus.Framework.Pure
