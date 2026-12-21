import Theseus.Framework.LowerProof
import Theseus.CoreRules

/-! The target may schedule a comparison either way. The source carries
that choice explicitly. Exclude ambiguous pointer equality on application,
which can add a third kind of choice on malformed scalar stacks. -/
namespace Theseus.Framework.Lower
open CoreLife

def plain : Config → Bool
  | .live (.cmp _ .eq _ :: _) (.ptr x :: .ptr y :: _) m => !m.unspecifiedEq x y
  | _ => true

def PlainCmp (s : Config) := plain s = true
def ScalarOrders (s : Config) : Prop := ∀ {n t}, Prefix n s t → PlainCmp t

variable {p : Program} {s : Config} {u : State} {n : Nat} {k : Pending} {vs : Stack}
  {m : Memory}

def fixedSuccessors (p : Program) (s : State) :=
  outgoing p s = ((step p s).map Prod.snd).toList

theorem fixedSuccessors.unique {x y : State} (one : fixedSuccessors p x) (a : Step p .all x u)
    (b : Step p .all x y) : u = y := by
  have l := mem_outgoing.mpr a
  have r := mem_outgoing.mpr b
  rw [one] at l r
  cases eq : step p x <;> simp [eq] at l r
  exact l.trans r.symm

private theorem noCmp (op : Op) (site : String) (ord : Order)
    (ok : PlainCmp (.live (.cmp site op ord :: k) vs m)) :
    fixedSuccessors p (.live ((Cmd.cmp site op ord).code :: k.map Cmd.code) vs m) := by
  cases vs with
  | nil => rfl
  | cons v vs =>
    cases v <;> try rfl
    rename_i x
    cases vs with
    | nil => rfl
    | cons w vs =>
      cases w <;> try rfl
      rename_i y
      cases op <;> try rfl
      change (!m.unspecifiedEq x y) = true at ok
      have no : m.unspecifiedEq x y = false := by simpa using ok
      let focus := State.live ((Cmd.cmp site .eq ord).code :: k.map Cmd.code)
        (.ptr x :: .ptr y :: vs) m
      change ((step p focus).map Prod.snd).toList ++
        (if m.unspecifiedEq x y then [.live (k.map Cmd.code) (boolean true :: vs) m] else []) = _
      rw [no]
      simp [focus]

private theorem scheduled (t : Test) :
    outgoing p (.live ((Cmd.compare t).code :: k.map Cmd.code) vs m) =
      [(runCmd .left (.compare t) k vs m).image,(runCmd .right (.compare t) k vs m).image] := by
  rcases t with ⟨site,op,a,b⟩
  rcases a with ⟨_,_⟩|⟨_,⟨_⟩|⟨_,_,_⟩⟩ <;>
    rcases b with ⟨_,_⟩|⟨_,⟨_⟩|⟨_,_,_⟩⟩ <;> cases op <;> rfl

private theorem selected (c : Cmd)
    (ok : PlainCmp (.live (c :: k) vs m)) (notTest : ∀ t, c ≠ .compare t) :
    fixedSuccessors p (.live (c.code :: k.map Cmd.code) vs m) := by
  cases c
  case compare t => exact False.elim (notTest t rfl)
  case cmp => exact noCmp _ _ _ ok
  case val v => cases v <;> rfl
  case place a => cases a <;> rfl
  case perform a => cases a <;> rfl
  case add =>
    match vs with
    | [] => rfl
    | [x] => cases x <;> rfl
    | x :: y :: _ => cases x <;> cases y <;> rfl
  case plus a => cases a with | mk site lhs rhs => cases rhs <;> rfl
  all_goals rfl

theorem Move.reflect (step : Step p .all s.image u) (ready : Clean s)
    (ok : PlainCmp s) : ∃ t, Move s t ∧ t.image = u := by
  cases s with
  | final => exact False.elim (final_no_step .done step)
  | live pc vs m =>
    by_cases test : ∃ t k, pc = Cmd.compare t :: k
    · obtain ⟨t,k,rfl⟩ := test
      have mem := mem_outgoing.mpr step
      change u ∈ outgoing p (.live ((Cmd.compare t).code :: k.map Cmd.code) vs m) at mem
      rw [scheduled] at mem
      rcases List.mem_cons.mp mem with l | r
      · exact ⟨_,.take .left,l.symm⟩
      · exact ⟨_,.take .right,(List.mem_singleton.mp r).symm⟩
    · have one : fixedSuccessors p (Config.live pc vs m).image := by
        cases pc with
        | nil => rfl
        | cons c k => exact selected c ok (by rintro t rfl; exact test ⟨t,k,rfl⟩)
      exact ⟨_,.take .left,one.unique ((Move.take .left).matches ready).1 step⟩

theorem ScalarOrders.next (ok : ScalarOrders s) {t : Config} (move : Move s t) :
    ScalarOrders t := fun path => ok (.cons move path)

theorem Prefix.reflect (path : Steps p .all n s.image u) (ready : Clean s)
    (safe : ScalarOrders s) : ∃ t, Prefix n s t ∧ t.image = u := by
  generalize hs : s.image = x at path
  induction path generalizing s with
  | refl => exact ⟨_,.refl,hs⟩
  | cons step _ ih =>
    subst_vars
    obtain ⟨mid,move,eq⟩ := Move.reflect step ready (safe .refl)
    obtain ⟨t,route,last⟩ := ih (move.clean ready) (safe.next move) eq
    exact ⟨t,.cons move route,last⟩

#print axioms Move.reflect
#print axioms Prefix.reflect
end Theseus.Framework.Lower
