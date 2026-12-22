import Window

/-! Consumer of the inferred four-argument window contract. Its two independent
    scalar arguments bound a half-open interval in any input array. -/
namespace Args.WindowClient
open Theseus Framework.Buffer.Scalar Logic Logic.Indexed Iris Iris.BI Sample
local bi (IProp CppGF)

def encode (x : Int × Int) : Extras 2 := fun j => if j = 0 then x.1 else x.2

def layout : Layout (Int × Int) := layoutOf Window.selected fun a n x =>
  [.int x.1, .ptr a, .int x.2, .int n]

def answer (xs : List Int) (x : Int × Int) : Int :=
  xs.countP (fun y => decide (x.1 ≤ y ∧ y < x.2))

theorem contract : Contract program "_Z6windowiPKiii" layout
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 6) answer :=
  Contract.reindex Window.correct (D' := fun xs _ => xs.length ≤ 2147483647)
    (R' := answer) encode (fun _ _ h => h) (fun _ _ _ => rfl)

def argument (l ptr h len : Expr) : Pack.Role 2 → Expr
  | .arg j => if j = 0 then l else h
  | .base => ptr
  | .length => len

variable {m : Memory} {a : Addr} {xs : List Int} {lo hi : Int} {l ptr h len : Expr}

theorem inputs (low : Eval program l m (.num lo) m)
    (data : Eval program ptr m (.ptr a) m) (high : Eval program h m (.num hi) m)
    (size : Eval program len m (.num xs.length) m) :
    List.Forall₂ (fun e v => Eval program e m v m) [l,ptr,h,len]
      ((layout a xs.length (lo,hi)).map Arg.value) := by
  apply Pack.premises Window.selected Window.roles
    (x := encode (lo,hi)) (a := a) (len := xs.length) (m := m) (argument l ptr h len)
  intro r
  cases r with
  | base => exact data
  | length => exact size
  | arg j =>
    by_cases eq : j = 0
    · subst j; exact low
    · simpa [argument,Pack.Role.value,encode,eq] using high

theorem allOrders (c : View) (lo hi : Int) (i : Info) (k : Code) (vs : Stack)
    (order : List (Expr × Nat)) (perm : order.Perm [l,ptr,h,len].zipIdx)
    (ok : c.xs.length ≤ 2147483647) (room : c.caller.blocks.size + 6 ≤ 2^31)
    (low : Eval program l c.caller (.num lo) c.caller)
    (data : Eval program ptr c.caller (.ptr c.base) c.caller)
    (high : Eval program h c.caller (.num hi) c.caller)
    (size : Eval program len c.caller (.num c.xs.length) c.caller) :
    Fits (answer c.xs (lo,hi)) ∧ ∃ out, StateAt c out 6 [] ∧
      To program (.live (callCode i "_Z6windowiPKiii" order ++ k) vs c.caller)
        (.live k (.num (answer c.xs (lo,hi)) :: vs) out) :=
  contract.order (lo,hi) ok room (inputs (xs := c.xs) low data high size) perm

theorem client (γ : GName) (g : Nat) (i : Info) (ok : xs.length ≤ 2147483647)
    (room : m.blocks.size + 6 ≤ 2^31) (runtime : m.constantFloor = none)
    (within : a.block < m.blocks.size) (range : xs ≠ [] → Range m a xs.length)
    (low : Eval program l m (.num lo) m) (data : Eval program ptr m (.ptr a) m)
    (high : Eval program h m (.num hi) m) (size : Eval program len m (.num xs.length) m) :
    Expression γ program (.call i "_Z6windowiPKiii" [l,ptr,h,len]) m (slice γ a g xs)
      (fun e out events => iprop(⌜e = .value (.num (answer xs (lo,hi))) ∧ Fits (answer xs (lo,hi)) ∧
        events = [] ∧ Framework.Buffer.Footprint m out a 6 ∧
        (∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)⌝ ∗ slice γ a g xs)) :=
  contract.call (lo,hi) ok room runtime within range (inputs (xs := xs) low data high size)

def empty : View := ⟨{},⟨0,0⟩,[],rfl,by decide,by simp⟩

/-- Evaluate high, length, low and the null pointer, leaving the caller stack intact. -/
theorem nullCall (i : Info) (k : Code) (vs : Stack) (lo hi : Int) :
    ∃ out, StateAt empty out 6 [] ∧
      To program (.live (.invoke i "_Z6windowiPKiii" [2,3,0,1] :: k)
        (.ptr ⟨0,0⟩ :: .num lo :: .num 0 :: .num hi :: vs) empty.caller)
        (.live k (.num 0 :: vs) out) :=
  (contract empty (lo,hi) (Nat.zero_le _) (by decide) i k vs [2,3,0,1]
    (.ptr ⟨0,0⟩ :: .num lo :: .num 0 :: .num hi :: vs) rfl).2

theorem scalarBounds (n : Nat)
    (typed : ∀ v, Value.num v ∈ (layout a n (lo,hi)).map Arg.value → Fits v) :
    Fits n ∧ Fits lo ∧ Fits hi := by
  obtain ⟨size,bound⟩ :=
    (Pack.bounds Window.selected Window.roles Window.binding a n (encode (lo,hi))).mp typed
  exact ⟨size,bound 0,bound 1⟩

def swapped : List (Pack.Role 2) := [.arg 1,.base,.arg 0,.length]

theorem swappedContract : Contract program "_Z6windowiPKiii"
    (fun a n x => Pack.layout Window.selected swapped a n (encode x))
    (fun xs _ => xs.length ≤ 2147483647) (fun _ => 6) (fun xs x => answer xs x.swap) :=
  contract.reindex (D' := fun xs _ => xs.length ≤ 2147483647)
    (R' := fun xs x => answer xs x.swap) Prod.swap (fun _ _ h => h) (fun _ _ _ => rfl)

/-- The swapped assignment is type-correct. It actually passes the opposite
    interval and changes the answer on the public main's input. -/
theorem swapChanges (a : Addr) (n : Nat) (lo hi : Int) :
    Pack.Valid Window.selected swapped ∧
    Pack.layout Window.selected swapped a n (encode (lo,hi)) = layout a n (hi,lo) ∧
    answer [4,0,5,4,1] (1,5) = 3 ∧ answer [4,0,5,4,1] (5,1) = 0 := by
  exact ⟨by decide,rfl,by decide,by decide⟩

theorem rejectPointer :
    ¬ Pack.Valid Window.selected ([.base,.arg 0,.arg 1,.length] : List (Pack.Role 2)) :=
  by decide

#print axioms contract
#print axioms inputs
#print axioms allOrders
#print axioms client
#print axioms nullCall
#print axioms scalarBounds
#print axioms swappedContract
#print axioms swapChanges
#print axioms rejectPointer
end Args.WindowClient
