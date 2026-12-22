import Imported
import Theseus.Framework.InvokePlan
import Theseus.Framework.Inspect
import Theseus.Logic.Normal

namespace App
open Theseus Framework Framework.Invoke Logic

-- The selected main has exactly one callee. The provider still needs a typed link.
def library := beforeMain program
def key := match library.funcs with | [f] => f.name | _ => ""

def stamped (xs : List Int) := List.replicate xs.length (6 : Int)

-- A length-only outcome lets this client observe 38. This is a witness
-- against the proposed postcondition. Proof.lean checks actual execution.
def sameLength (xs ys : List Int) := ys.length = xs.length

theorem Audit.insufficient : ¬ (∀ ys, sameLength [4,9,1] ys → 11 + ys.sum + 13 = 42) := by
  intro law
  exact (by decide : (38 : Int) ≠ 42) (law [4,9,1] rfl)

theorem Audit.enough : sameLength [4,9,1] (stamped [4,9,1]) ∧
    11 + (stamped [4,9,1]).sum + 13 = 42 := ⟨rfl, rfl⟩

def allowed (xs : List Int) := xs.length ≤ 2147483647

structure API (p : Program) : Prop where
  stamp : Buffer.Contract p key allowed (fun _ => 2) stamped

instance registered {p : Program} :
    Buffer.Caller.Interface (API p) p key allowed
      (fun _ => 2) stamped := ⟨API.stamp⟩

def window (xs : List Int) (j : Nat) := xs.take j ++ (xs.drop j).map (fun _ => (6 : Int))

def Representation : Prop := ∀ xs j, window xs j = (suffix 6).image xs j
def Store : Prop := ∀ (xs : List Int) j, j + 1 ≤ xs.length →
  (window xs (j + 1)).set j 6 = window xs j
def Provider : Prop := ∀ {p : Program}, Header.Linked library p → API p
def Client : Prop := ∀ {p : Program}, initial p = initial program →
  Header.Linked library p → VerifiedMain p (· = 42) (fun _ => False)

def Claim (p : Program) : Prop :=
  Header.Linked library p ∧ API p ∧ VerifiedMain p (· = 42) (fun _ => False) ∧
  NormalResult p 42 ∧ (∀ o, OutcomeOf p o ↔ o = .normal 42)

theorem nonempty : allowed [4, 9, 1] := by unfold allowed; decide

end App
