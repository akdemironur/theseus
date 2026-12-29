import Calls
import Theseus.ArgumentEvents
import Theseus.Logic.RefBody

/-! Both call expressions come from tests/argument_events.cpp. The proofs
    quantify over the live scalar object, caller code and saved stack. -/
namespace Example
open Theseus Theseus.ArgumentEvents Theseus.Logic Theseus.Logic.Source

private def site (n : Nat) : Info × String × List Expr :=
  match calls.funcs[n]? with
  | some { body := .block [.ret (some (.call i f args))], .. } => (i,f,args)
  | _ => (default,"",[])

private def pair := site 2
private def triple := site 3
private def arg (s : Info × String × List Expr) (j : Nat) : Expr :=
  s.2.2[j]?.getD (.lit default (-1))

private theorem pairCall : ValueCall calls pair.2.1 pair.2.2 := by
  refine ⟨rfl,_,rfl,rfl,?_⟩
  decide

private theorem tripleCall : ValueCall calls triple.2.1 triple.2.2 := by
  refine ⟨rfl,_,rfl,rfl,?_⟩
  decide

variable (k : Code) (vs : Stack)

section Pair
variable (u : Slot "d5")

private theorem readArg (n : Int) (h : Fits n) :
    Init (u.atValue n) (arg pair 0) [.load u.addr n,.capture n] (.num n) (u.atValue n) :=
  .read u.get (u.access n) h

private theorem preArg :
    Init (u.atValue 0) (arg pair 1)
      [.load u.addr 0,.store u.addr 1,.load u.addr 1,.capture 1] (.num 1) (u.atValue 1) := by
  rw [← u.overwrite 0 1]
  exact .pre u.get (u.access 0) (by unfold Fits; decide) rfl (by unfold Fits; decide)

theorem pairDefined : Defined pair.2.2 (u.atValue 0) := by
  intro xs sel
  have h := mem_permutations_iff.mpr (select_iff.mp sel)
  change xs ∈ [[(arg pair 0,0),(arg pair 1,1)],[(arg pair 1,1),(arg pair 0,0)]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact ⟨_,_,_,.next (readArg u 0 (by unfold Fits; decide)) (.next (preArg u) .done)⟩
  · exact ⟨_,_,_,.next (preArg u) (.next (readArg u 1 (by unfold Fits; decide)) .done)⟩

theorem preBeforeRead :
    Observed calls pair.1 pair.2.1 pair.2.2 k vs (u.atValue 0)
      [(1,.load u.addr 0),(1,.store u.addr 1),(1,.load u.addr 1),(1,.capture 1),
       (0,.load u.addr 1),(0,.capture 1)] [.num 1,.num 1] (u.atValue 1) := by
  apply (pairCall.events (pairDefined u)).mpr
  refine ⟨[(arg pair 1,1),(arg pair 0,0)],_,_,select_iff.mpr (.swap _ _ _),
    .next (preArg u) (.next (readArg u 1 (by unfold Fits; decide)) .done),rfl,?_⟩
  change Parameters [1,0] [.num 1,.num 1] _
  simp [Parameters]
  rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl
end Pair

section Triple
variable (u : Slot "d6")

private theorem postArg (j : Nat) (small : j < 3) (n : Int) (h : Fits n) (h' : Fits (n+1)) :
    Init (u.atValue n) (arg triple j) [.load u.addr n,.store u.addr (n+1),.capture n]
      (.num n) (u.atValue (n+1)) := by
  rw [← u.overwrite n (n+1)]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> exact .post u.get (u.access n) h rfl h'

private theorem threeGroups (a b c : Nat) (ha : a < 3) (hb : b < 3) (hc : c < 3) :
    Groups (u.atValue 0) [(arg triple a,a),(arg triple b,b),(arg triple c,c)]
      [.load u.addr 0,.store u.addr 1,.capture 0,
       .load u.addr 1,.store u.addr 2,.capture 1,
       .load u.addr 2,.store u.addr 3,.capture 2]
      [.num 0,.num 1,.num 2] (u.atValue 3) :=
  .next (postArg u a ha 0 (by unfold Fits; decide) (by unfold Fits; decide))
    (.next (postArg u b hb 1 (by unfold Fits; decide) (by unfold Fits; decide))
      (.next (postArg u c hc 2 (by unfold Fits; decide) (by unfold Fits; decide)) .done))

theorem tripleDefined : Defined triple.2.2 (u.atValue 0) := by
  intro xs sel
  have h := mem_permutations_iff.mpr (select_iff.mp sel)
  let a := (arg triple 0,0)
  let b := (arg triple 1,1)
  let c := (arg triple 2,2)
  change xs ∈ [[a,b,c],[b,a,c],[b,c,a],[a,c,b],[c,a,b],[c,b,a]] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨_,_,_,threeGroups u _ _ _ (by decide) (by decide) (by decide)⟩

theorem middleFirst :
    Observed calls triple.1 triple.2.1 triple.2.2 k vs (u.atValue 0)
      [(1,.load u.addr 0),(1,.store u.addr 1),(1,.capture 0),
       (0,.load u.addr 1),(0,.store u.addr 2),(0,.capture 1),
       (2,.load u.addr 2),(2,.store u.addr 3),(2,.capture 2)]
      [.num 1,.num 0,.num 2] (u.atValue 3) := by
  apply (tripleCall.events (tripleDefined u)).mpr
  refine ⟨_,_,_,?_,threeGroups u 1 0 2 (by decide) (by decide) (by decide),rfl,?_⟩
  · exact select_iff.mpr (.swap _ _ _)
  · change Parameters [1,0,2] [.num 0,.num 1,.num 2] _
    simp [Parameters]
    rintro _ _ (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> rfl

theorem rejectInterleaving (rest : List (Nat × Event)) (formal : Stack) (out : Memory) :
    ¬ Observed calls triple.1 triple.2.1 triple.2.2 k vs (u.atValue 0)
      ((1,.load u.addr 0) :: (0,.load u.addr 0) :: rest) formal out := by
  rw [tripleCall.events (tripleDefined u)]
  rintro ⟨xs,es,_,_,_,eq,_⟩
  generalize xs.map Prod.snd = order at eq
  rcases order with _|⟨j,js⟩ <;> rcases es with _|⟨e,es⟩ <;> simp [tag] at eq
  obtain ⟨⟨rfl,rfl⟩,eq⟩ := eq
  cases es <;> simp [tag] at eq

-- Evaluation order would incorrectly put the initial zero in the first slot.
theorem rejectWrongSlot :
    ¬ Parameters [1,0,2] [.num 0,.num 1,.num 2] [.num 0,.num 1,.num 2] := by
  intro h
  have wrong := h.2 0 (.num 1) (by simp)
  cases wrong

end Triple

end Example
