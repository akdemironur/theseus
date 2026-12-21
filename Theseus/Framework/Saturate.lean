import Init

/-!
Independent replay for two small equational languages. In the first,
composition is addition and the outer function is remainder at a fixed
positive capacity. In the second, composition is concatenation and the
outer function reverses a list of whole values. The island index is fixed
for an entire derivation. Neither language embeds an effect, heap read,
dependent access, user theorem or cast.
-/
namespace Theseus.Framework.Saturate

inductive Island where
  | offset | sequence
  deriving DecidableEq, Repr

inductive Tree where
  | first | second | one
  | join (a b : Tree)
  | outer (a : Tree)
  | cons (a : Tree)
  deriving DecidableEq, Repr

def Tree.size : Tree → Nat
  | .join a b => 1 + a.size + b.size
  | .outer a | .cons a => 1 + a.size
  | _ => 1

def Tree.index (n h i : Nat) : Tree → Nat
  | .first => h
  | .second => i
  | .one => 1
  | .join a b => a.index n h i + b.index n h i
  | .outer a => a.index n h i % n
  | .cons a => 1 + a.index n h i

def Tree.chain {α : Type} (x : α) (xs ys : List α) : Tree → List α
  | .first => xs
  | .second => ys
  | .one => [x]
  | .join a b => a.chain x xs ys ++ b.chain x xs ys
  | .outer a => (a.chain x xs ys).reverse
  | .cons a => x :: a.chain x xs ys

def Equal (k : Island) (a b : Tree) : Prop :=
  match k with
  | .offset => ∀ n, 0 < n → ∀ h i, a.index n h i = b.index n h i
  | .sequence => ∀ {α : Type} (x : α) (xs ys : List α), a.chain x xs ys = b.chain x xs ys

theorem Equal.symm {k : Island} {a b : Tree} (eq : Equal k a b) : Equal k b a := by
  cases k
  · exact fun n pos h i => (eq n pos h i).symm
  · exact fun x xs ys => (eq x xs ys).symm

theorem Equal.trans {k : Island} {a b c : Tree} (e : Equal k a b) (f : Equal k b c) :
    Equal k a c := by
  cases k
  · exact fun n pos h i => (e n pos h i).trans (f n pos h i)
  · exact fun x xs ys => (e x xs ys).trans (f x xs ys)

/-- A closed set of source-independent root equations. No associativity
or commutativity matching modulo an unproved theory. -/
def root : Island → Tree → Option Tree
  | _, .join (.join a b) c => some (.join a (.join b c))
  | .offset, .outer (.join (.outer a) b) => some (.outer (.join a b))
  | .offset, .join .one a => some (.join a .one)
  | .sequence, .outer (.cons a) => some (.join (.outer a) .one)
  | .sequence, .join .one a => some (.cons a)
  | _, _ => none

theorem rootSound {k : Island} {a b : Tree} (proved : root k a = some b) :
    Equal k a b := by
  unfold root at proved
  split at proved
  · cases proved
    cases k
    · exact fun _ _ _ _ => Nat.add_assoc _ _ _
    · exact fun _ _ _ => List.append_assoc _ _ _
  · cases proved
    exact fun _ _ _ _ => Nat.mod_add_mod _ _ _
  · cases proved
    exact fun _ _ _ _ => Nat.add_comm _ _
  · cases proved
    exact fun _ _ _ => List.reverse_cons
  · cases proved
    exact fun _ _ _ => rfl
  · contradiction

inductive Frame where
  | left (sibling : Tree)
  | right (sibling : Tree)
  | outer
  | cons
  deriving DecidableEq, Repr

def Frame.plug (a : Tree) : Frame → Tree
  | .left b => .join a b
  | .right b => .join b a
  | .outer => .outer a
  | .cons => .cons a

theorem Equal.congr {k : Island} {a b : Tree} (e : Equal k a b) (f : Frame) :
    Equal k (f.plug a) (f.plug b) := by
  cases k
  · intro n pos h i
    cases f <;> simp only [Frame.plug,Tree.index,e n pos h i]
  · intro α x xs ys
    cases f <;> simp only [Frame.plug,Tree.chain,e x xs ys]

inductive Proof where
  | law (input : Tree)
  | congr (frame : Frame) (child : Proof)
  | back (child : Proof)
  | via (l r : Proof)
  deriving DecidableEq, Repr

namespace Proof

def cost : Proof → Nat
  | .law _ => 1
  | .congr _ t | .back t => 1 + t.cost
  | .via a b => 1 + a.cost + b.cost

def run (k : Island) : Proof → Option (Tree × Tree)
  | .law a => match root k a with
    | some b => if a = b then none else some (a,b)
    | none => none
  | .congr f t => match t.run k with
    | some (a,b) => some (f.plug a, f.plug b)
    | none => none
  | .back t => match t.run k with
    | some (a,b) => some (b,a)
    | none => none
  | .via l r => match l.run k, r.run k with
    | some (a,b), some (c,d) => if b = c ∧ a ≠ d then some (a,d) else none
    | _, _ => none

private theorem sound {k : Island} {a b : Tree} {t : Proof}
    (ok : t.run k = some (a,b)) : Equal k a b := by
  induction t generalizing a b with
  | law input =>
    simp only [run] at ok
    split at ok
    · rename_i rhs found
      split at ok
      · contradiction
      · cases ok
        exact rootSound found
    · contradiction
  | congr f t ih =>
    simp only [run] at ok
    split at ok
    · rename_i x y child
      cases ok
      exact (ih child).congr f
    · contradiction
  | back t ih =>
    simp only [run] at ok
    split at ok
    · rename_i x y child
      cases ok
      exact (ih child).symm
    · contradiction
  | via l r il ir =>
    simp only [run] at ok
    split at ok
    · rename_i x y z w left right
      split at ok
      · rename_i middle
        cases ok
        rw [middle.1] at left
        exact (il left).trans (ir right)
      · contradiction
    · contradiction

/-- Reject cycles even if their repeated vertex is hidden across two
transitivity nodes. Only well-typed edges survive the separate run check. -/
def trail (k : Island) : Proof → List Tree
  | .law t => t :: (root k t).toList
  | .congr f p => (p.trail k).map (fun a => f.plug a)
  | .back p => (p.trail k).reverse
  | .via l r => l.trail k ++ (r.trail k).tail

def check (k : Island) (a b : Tree) (t : Proof) : Bool :=
  decide (t.cost ≤ 64) && decide (a.size + b.size ≤ 128) &&
  decide (((t.trail k).map Tree.size).sum ≤ 128) && decide (t.trail k).Nodup &&
  decide (t.run k = some (a,b))

theorem replay {k : Island} {a b : Tree} {t : Proof}
    (ok : check k a b t = true) : Equal k a b :=
  sound (of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2)

end Proof
end Theseus.Framework.Saturate
