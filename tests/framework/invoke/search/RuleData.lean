import Theseus.Framework.ClientSearch

/-! Small search controls, independent of all application rules. -/
namespace DataSearch

structure Entry where
  amount : Nat
  enabled : Bool

structure Menu where
  options : List Entry

inductive Ready (m : Menu) : Prop where
  | ok

def Within (n : Nat) := n ≤ 9

@[cpp_client_law] theorem check {m : Menu} (_ : Ready m) (e : Entry)
    (_ : e.enabled = true) (fits : e.amount ≤ 9) : Within e.amount := fits

def three : Menu := ⟨[⟨8,true⟩,⟨3,false⟩,⟨3,true⟩]⟩
def disabled : Menu := ⟨[⟨3,false⟩]⟩
def many : Menu := ⟨List.replicate 65 ⟨3,true⟩⟩

-- The first conclusion mismatches. The second matches but leaves
-- a false premise. The third succeeds only with both rollbacks.
set_option trace.Theseus.client.search true in
theorem last (_ : Ready three) : Within 3 := by cpp_client

example (_ : Ready disabled) : Within 3 := by
  fail_if_success cpp_client
  exact last .ok

/-- error: ambiguous premise of DataSearch.check at Ready -/
#guard_msgs in
example (_ _ : Ready three) : Within 3 := by cpp_client

/-- error: public list budget exceeded -/
#guard_msgs in
example (_ : Ready many) : Within 3 := by cpp_client

#print axioms last

end DataSearch
