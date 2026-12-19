import Theseus.Library.IntList.ClientSyntax
import Theseus.Library.ScalarExit

/-! One pair of disjoint list footprints and a younger output integer.
Keep a physical coverage invariant to show that nothing remains live
after scope exit. Both lists can be chosen as the active receiver. -/
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed

structure Pair (V : View) (m : Memory) (j : Nat) (s t : Site) (xs ys : List Node) : Prop where
  left : V.live m s xs
  right : V.live m t ys
  separate : ∀ i, footprint s xs i → ¬footprint t ys i
  outside : ¬footprint s xs j
  other : ¬footprint t ys j
  bound : j < m.blocks.size
  cover : ∀ (i : Nat) b, m.blocks[i]? = some (some b) →
    footprint s xs i ∨ footprint t ys i ∨ (i = j ∧ ScalarExit.Simple b)

section
variable {V : View} {m out : Memory} {j i : Nat} {s t : Site} {xs ys : List Node}
  {a : Action} {b : Block}

theorem Pair.swap (c : Pair V m j s t xs ys) : Pair V m j t s ys xs :=
  ⟨c.right,c.left,fun i y x => c.separate i x y,c.other,c.outside,c.bound,fun i b live =>
    or_left_comm.mp (c.cover i b live)⟩

theorem Pair.simple (c : Pair V m j s t xs ys) (live : m.blocks[j]? = some (some b)) :
    ScalarExit.Simple b := (((c.cover j b live).resolve_left c.outside).resolve_left c.other).2

theorem stays (own : footprint s xs i) (kept : ¬a.reclaimed xs i) :
    footprint s (a.next m xs) i := by
  rcases own with site|node
  · exact .inl site
  right
  cases a with
  | empty => exact node
  | push => exact inside_cons.mpr (.inr node)
  | pop =>
    cases xs with
    | nil => exact (inside_nil node).elim
    | cons _ _ => exact (inside_cons.mp node).resolve_left kept
  | reverse => exact inside_reverse.mpr node
  | clear => exact (kept node).elim

theorem Pair.after (c : Pair V m j s t xs ys) (live : V.live out s (a.next m xs))
    (step : Effect m out s xs a) (extra : ∀ i, a.extra i → i = j) :
    Pair V out j s t (a.next m xs) ys := by
  have active := V.preserve c.right step c.swap.separate (by
    intro i own change
    exact c.other (extra i change ▸ own))
  refine ⟨live,active,fun i left right => V.separate c.right c.swap.separate right left,?_,?_,?_,?_⟩
  · rintro (site|node)
    · exact c.outside (.inl site)
    · exact (Action.source node).elim (fun old => c.outside (.inr old)) (Nat.not_le_of_lt c.bound)
  · exact c.other
  · rw [step.size]
    exact Nat.lt_add_right _ c.bound
  intro i b hb
  by_cases old : i < m.blocks.size
  · have present : m.blocks[i]? = some m.blocks[i] := Array.getElem?_eq_getElem old
    cases eq : m.blocks[i] with
    | none =>
      rw [step.dead i (present.trans (congrArg some eq))] at hb
      cases hb
    | some original =>
      have before := present.trans (congrArg some eq)
      have kept : ¬a.reclaimed xs i := by intro freed; rw [step.freed _ freed] at hb; cases hb
      rcases c.cover i original before with left | right | ⟨rfl,simple⟩
      · exact .inl (stays left kept)
      · exact .inr (.inl right)
      · obtain ⟨cells,modified⟩ := step.shape i original before kept
        cases Option.some.inj (Option.some.inj (hb.symm.trans modified))
        exact .inr (.inr ⟨rfl,simple⟩)
  · by_cases fresh : inside (a.next m xs) i
    · exact .inl (.inr fresh)
    rw [step.retired i (Nat.le_of_not_lt old) (Array.getElem?_eq_some_iff.mp hb).choose fresh] at hb
    cases hb

end

structure Places where
  left : Nat
  right : Nat
  result : Nat

def Places.a (r : Places) (f : File) : Site := ⟨f.a,r.left⟩
def Places.b (r : Places) (f : File) : Site := ⟨f.b,r.right⟩
def Places.out (r : Places) : Addr := ⟨r.result,0⟩

def Places.scope (r : Places) (f : File) : Scope :=
  {names := [(f.out,r.out),(f.b,(r.b f).loc),(f.a,(r.a f).loc)],
   owned := [r.result,r.right,r.left],
   exits := [(dtorName,.loc (r.b f).loc),(dtorName,.loc (r.a f).loc)]}

structure Context (V : View) (m : Memory) (f : File) (r : Places) (xs ys : List Node) : Prop where
  pair : Pair V m r.result (r.a f) (r.b f) xs ys
  distinct : f.Distinct
  scopes : m.scopes = [r.scope f,{}]

variable {V : View} {m : Memory} {xs ys : List Node} {f : File} {r : Places}

theorem Context.first (c : Context V m f r xs ys) :
    m.lookup f.a = .ok (.loc (r.a f).loc) := by
  simp [Memory.lookup,c.scopes,Places.scope,List.lookup,
    beq_eq_false_iff_ne.mpr c.distinct.1,beq_eq_false_iff_ne.mpr c.distinct.2.1]
  rfl

theorem Context.second (c : Context V m f r xs ys) :
    m.lookup f.b = .ok (.loc (r.b f).loc) := by
  simp [Memory.lookup,c.scopes,Places.scope,List.lookup,
    beq_eq_false_iff_ne.mpr c.distinct.2.2]
  rfl

theorem Context.output (c : Context V m f r xs ys) :
    m.lookup f.out = .ok (.loc r.out) := by
  simp [Memory.lookup,c.scopes,Places.scope,List.lookup]
  rfl

end Theseus.Library.IntList.Caller
