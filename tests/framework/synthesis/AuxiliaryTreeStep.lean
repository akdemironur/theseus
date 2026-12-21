import AuxiliaryTreeRead

namespace Theseus.Tests.TreeCells
open Framework Framework.Tree Framework.Buffer TreeInput
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def bump (a : Task) : Nat := match a.tree with
  | .empty => 0
  | .fork .. => 1

/-- The projected indices refer to the source loads, including the
intermediate arena after the first push. This relation and its iteration
are independent of the combinatorial schedule. -/
def Loaded (p : Program) (c : Input) (t : Shape) (seen : Nat)
    (a : Task) (rest : List Task) (indices : List Nat) : Prop :=
  match a with
  | ⟨.empty, _⟩ => indices = []
  | ⟨.fork l r, k⟩ => indices = [k, k+1] ∧ Both p c t seen l r k rest

theorem Loaded.length {p : Program} {c : Input} {t : Shape} {seen : Nat}
    {a : Task} {rest : List Task} {indices : List Nat}
    (h : Loaded p c t seen a rest indices) : indices.length = 2 * bump a := by
  obtain ⟨shape,k⟩ := a
  cases shape with
  | empty => rw [show indices = [] from h]; rfl
  | fork l r =>
    obtain ⟨rfl,_⟩ := (show indices = [k,k+1] ∧ Both p c t seen l r k rest from h)
    rfl

inductive Reads (p : Program) (c : Input) (t : Shape) :
    Nat → List Task → List Nat → Prop where
  | done {seen} : Reads p c t seen [] []
  | step {seen a rest next indices tail} (edge : Edge (a::rest) next)
      (loads : Loaded p c t seen a rest indices)
      (more : Reads p c t (seen + bump a) next tail) :
      Reads p c t seen (a::rest) (indices ++ tail)

def Advance (p : Program) (c : Input) (t : Shape) (seen : Nat)
    (a : Task) (rest next : List Task) : Prop :=
  Runs p c (frame c t 0 seen (a::rest).length) 5 (arena t (a::rest)) [step]
    (fun ρ n ys => ρ = frame c t 0 (seen + bump a) next.length ∧ n = 5 ∧ ys = arena t next ∧
      Loaded p c t seen a rest (pair a))

theorem advance {p : Program} {c : Input} {t : Shape} {seen : Nat}
    {a : Task} {rest next : List Task}
    (h : Valid t seen (a::rest)) (edge : Edge (a::rest) next) :
    Advance p c t seen a rest next := by
  obtain ⟨tree,k⟩ := a
  obtain ⟨bounded,space,limit⟩ := room h
  have fit : rest.length < capacity t := h.fits
  obtain ⟨hit,pop⟩ := remove fit ⟨tree,k⟩
  unfold Advance
  simp only [List.length_cons] at space ⊢
  cpp_range_run
  rw [show rest.length + 1 - 1 = rest.length by omega,pop,
    show (↑(rest.length+1 : Nat):Int)-1 = rest.length by omega]
  cases tree with
  | empty =>
    cases edge
    cpp_range_if False
    case guard => change (0:Int) < 0 ↔ False; decide
    all_goals first | contradiction | skip
    exact ⟨rfl,rfl,rfl,rfl⟩
  | fork l r =>
    cases edge
    have access := loads (p := p) (c := c) h
    obtain ⟨low,high⟩ := h.head.bound
    unfold capacity at low
    rw [(extent t).1] at high
    have grow := h.visit.1.fits
    simp only [List.length_cons] at grow
    have more : (left l k :: rest).length < capacity t := grow
    obtain ⟨blank,putLeft⟩ := insert fit (left l k)
    obtain ⟨blank',putRight⟩ := insert more (right l r k)
    simp only [List.length_cons] at blank' putRight
    rw [show (Tree.Task.mk (.fork l r) k).link = (k:Int) from rfl]
    apply Runs.branch True
    case guard =>
      cpp_range_run
      exact iff_true_intro (by omega)
    case negative => intro impossible; exact absurd trivial impossible
    case positive =>
      intro _
      apply Runs.block
      apply Runs.write access.first.read
      case ptr => cpp_range_run
      case idx => cpp_range_run
      case nonnegative => rfl
      case index => exact blank
      rw [putLeft]
      apply Runs.increase
      case hit => cpp_range_hit
      case ty => rfl
      case old => rfl
      case result => rfl
      case room => cpp_range_pure
      apply Runs.write access.second.read
      case ptr => cpp_range_run
      case idx => cpp_range_run
      case nonnegative => rw [Int.natCast_add,Int.natCast_one]
      case index => exact blank'
      rw [putRight]
      cpp_range_run
      refine ⟨?_,rfl,rfl,rfl,access⟩
      simp only [frame,bump,List.length_cons,Int.natCast_add,Int.natCast_one]
      rfl

#print axioms Loaded.length
#print axioms advance
end Theseus.Tests.TreeCells
