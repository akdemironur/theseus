import Theseus.Repairability.Channel
import Theseus.Repairability.Pairs
import Theseus.Repairability.Search

/-! Exact fixed-width communication for scalar calls. A single visible key with
many forced answers gives a lower bound. For sufficiency we replay the whole
caller on every input, demanding an explicit table entry at every call. -/
namespace Theseus.Repairability

abbrev Encoding := List ((Key × List Int) × Nat)
abbrev Decoding := List ((Key × Nat) × Int)
abbrev Route := Row × List Nat × List Nat

namespace Channel

variable {p : Program} {names : List String} {view : Lens} {s : State} {z : Int}
  {arity bits : Nat} {answer : Key → Int} {enc : Encoding} {dec : Decoding}
  {start : List Int → State} {rows : List Row}

/-- Restrict a channel to one invocation of the program. The supplied entry
    arguments are fixed, so the policy now depends on the visible key alone. -/
private theorem forced (final : ∀ o, view (.final o) = none)
    (h : Carries p names view answer z s) (k : Key) (before after : List Nat)
    (checked : ∀ n : Int, evaluate p names [(s,z)] view arity 0 before after k (n,[]) =
      some (.normal n,z)) : answer k = z := by
  obtain ⟨R,init,step⟩ := h
  let d : Solution p names [(s,z)] view (fun a => a.2 = []) := {
    policy := fun key => (answer key,[])
    legal := fun _ => rfl
    R := fun u want => want = z ∧ ∃ n, R u n
    start := by
      intro q hq
      obtain rfl := List.mem_singleton.mp hq
      exact ⟨rfl,init⟩
    step := by
      rintro u t _ ⟨rfl,n,r⟩ plain _ a mem
      have advance := successors_sound _ _ _ _ mem
      cases u with
      | final => cases advance
      | live =>
        have ok := step _ _ r
        simp only [plain] at ok
        obtain ⟨_,j,_,rt⟩ := ok.2.2 t advance
        exact ⟨rfl,j,rt⟩
    apply := by
      rintro u _ key resume ⟨rfl,n,r⟩ call
      cases u with
      | final => simp [final] at call
      | live =>
        have ok := step _ _ r
        simp only [call] at ok
        obtain ⟨t,eq,j,_,rt⟩ := ok
        exact ⟨t,eq,rfl,j,rt⟩
    finish := by
      rintro o _ ⟨rfl,n,r⟩
      exact step _ _ r
  }
  exact direct d 0 before after k checked

def outcome (p : Program) (names : List String) (view : Lens) (start : List Int → State)
    (arity : Nat) (key : Key) (n : Int) (r : Route) :=
  evaluate p names [(start r.1.1,r.1.2)] view arity 0 r.2.1 r.2.2 key (n,[])

theorem lower (final : ∀ o, view (.final o) = none) (key : Key) (clique : List Route)
    (members : ∀ r ∈ clique, r.1 ∈ rows) (unique : (clique.map (·.1.2)).Nodup)
    (checked : ∀ n : Int, clique.map (outcome p names view start arity key n) =
      clique.map (fun r => some (.normal n,r.1.2)))
    (possible : CanSend p names view start rows bits) : clique.length ≤ 2 ^ bits := by
  obtain ⟨encode,decode,works⟩ := possible
  have sub : clique.map (·.1.2) ⊆ (List.finRange (2 ^ bits)).map (decode key) := by
    intro y hy
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨_,List.mem_finRange (encode key r.1.1),
      forced final (works _ (members r mem)) key r.2.1 r.2.2
        (fun n => List.map_eq_map_iff.mp (checked n) _ mem)⟩
  simpa using unique.length_le_of_subset sub

def encode (bits : Nat) (enc : Encoding) (k : Key) (args : List Int) : Fin (2 ^ bits) :=
  let n := (enc.lookup (k,args)).getD 0
  ⟨n % (2 ^ bits), Nat.mod_lt n (Nat.two_pow_pos bits)⟩

def decode (dec : Decoding) (k : Key) (c : Fin (2 ^ bits)) : Int :=
  (dec.lookup (k,c.val)).getD 0

private def reply (bits : Nat) (enc : Encoding) (dec : Decoding)
    (args : List Int) (k : Key) : Option Int := do
  let n ← enc.lookup (k,args)
  if n < 2 ^ bits then dec.lookup (k,n) else none

private theorem replied {key : Key} {args : List Int} {n : Int}
    (hit : reply bits enc dec args key = some n) :
    decode dec key (encode bits enc key args) = n := by
  simp only [reply, Bind.bind, Option.bind_eq_some_iff] at hit
  obtain ⟨i,eq,h⟩ := hit
  split at h
  · rename_i lt; simp [decode,encode,eq,Nat.mod_eq_of_lt lt,h]
  · contradiction

private def run (p : Program) (names : List String) (view : Lens)
    (policy : Key → Option Int) (arity : Nat) (want : Int) : Nat → State → Bool
  | _, .final (.normal n) => n == want
  | _, .final _ => false
  | 0, .live .. => false
  | n+1, u@(.live k _ _) =>
    match view u with
    | some (key,resume) =>
      match (policy key).bind (fun y => resume (y,[])) with
      | none => false
      | some t => run p names view policy arity want n t
    | none =>
      let steps := successors p arity u
      let plain := match k with | .invoke _ f _ :: _ => !(names.contains f) | _ => true
      stable names u && plain && steps.2 && !steps.1.isEmpty && steps.1.all fun t =>
        (RollbackTrace.observe u t).isEmpty && run p names view policy arity want n t

private theorem run_sound {fuel : Nat} {policy : Key → Option Int}
    (agrees : ∀ k v, policy k = some v → answer k = v)
    (ok : run p names view policy arity z fuel s = true) : Carries p names view answer z s := by
  refine ⟨fun u n => run p names view policy arity z n u = true, ⟨fuel,ok⟩, ?_⟩
  intro u n h
  cases u with
  | final o => cases o <;> simp [run] at h <;> simp [h]
  | live k vs m =>
    cases n with
    | zero => contradiction
    | succ n =>
      simp only [run] at h
      cases e : view (.live k vs m) with
      | some x =>
        obtain ⟨key,resume⟩ := x
        simp only [e] at h ⊢
        split at h
        · contradiction
        rename_i t eq
        obtain ⟨y,hit,ret⟩ := Option.bind_eq_some_iff.mp eq
        exact ⟨t,by rw [agrees _ _ hit,ret],n,Nat.lt_succ_self _,h⟩
      | none =>
        simp only [e,Bool.and_eq_true,List.all_eq_true,List.isEmpty_iff] at h ⊢
        obtain ⟨⟨⟨⟨_,plain⟩,full⟩,nonempty⟩,branches⟩ := h
        refine ⟨?_,?_,fun t st => ?_⟩
        · split at plain <;> simp_all
        · obtain ⟨t,mem⟩ := List.exists_mem_of_ne_nil _ (by simpa using nonempty)
          exact ⟨_,successors_sound _ _ _ _ mem⟩
        · have branch := branches t (successors_complete _ _ _ _ full st)
          exact ⟨branch.1,n,Nat.lt_succ_self _,branch.2⟩

def coversAll (p : Program) (names : List String) (view : Lens) (start : List Int → State)
    (rows : List Row) (bits : Nat) (enc : Encoding) (dec : Decoding) (arity fuel : Nat) :=
  rows.all fun q =>
    run p names view (reply bits enc dec q.1) arity q.2 fuel (start q.1)

theorem upper {fuel : Nat}
    (ok : coversAll p names view start rows bits enc dec arity fuel = true) :
    CanSend p names view start rows bits :=
  ⟨encode bits enc, decode dec, fun q hq =>
    run_sound (fun _ _ h => replied h) (List.all_eq_true.mp ok q hq)⟩

theorem minimum (p : Program) (names : List String) (view : Lens) (start : List Int → State)
    (rows : List Row) (bits : Nat) (enc : Encoding) (dec : Decoding) (arity fuel : Nat)
    (key : Key) (clique : List Route)
    (final : ∀ o, view (.final o) = none)
    (ok : coversAll p names view start rows bits enc dec arity fuel = true)
    (members : ∀ r ∈ clique, r.1 ∈ rows)
    (unique : (clique.map (·.1.2)).Nodup)
    (tooFew : bits = 0 ∨ 2 ^ (bits - 1) < clique.length)
    (checked : ∀ n : Int, clique.map (outcome p names view start arity key n) =
      clique.map (fun r => some (.normal n,r.1.2))) :
    MinimumBits p names view start rows bits := by
  refine ⟨upper ok,fun b h possible => ?_⟩
  have need := lower final key clique members unique checked possible
  have bound : 2 ^ b ≤ 2 ^ (bits - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Channel

structure Requirements where
  bits : Nat
  key : Key
  clique : List Route
  encoder : Encoding
  decoder : Decoding
  deriving Repr, Lean.ToJson

/-- Assign a fresh message for each distinct demanded result at each visible
    key. A key with the most messages supplies the proposed forced paths. -/
def discoverRequirements (rows : List Row) (scan : Report) : Option Requirements := do
  guard scan.cuts.isEmpty
  let mut used : Std.HashMap (Key × List Int) Int := {}
  let mut codes : Std.HashMap (Key × Int) Nat := {}
  let mut groups : Std.HashMap Key (Array Route) := {}
  let mut best : Key × Array Route := (("",[]),#[])
  let mut enc := []
  let mut dec := []
  for w in scan.rows do
    let q ← rows[w.idx]?
    guard (q.2 == w.expected)
    let input := (w.key,q.1)
    if let some prior := used[input]? then
      guard (prior == q.2)
      continue
    used := used.insert input q.2
    if let some code := codes[(w.key,q.2)]? then
      enc := (input,code) :: enc
    else
      let bucket := groups.getD w.key #[]
      let code := bucket.size
      codes := codes.insert (w.key,q.2) code
      enc := (input,code) :: enc
      dec := ((w.key,code),q.2) :: dec
      let bucket := bucket.push (q,w.path,w.tail)
      groups := groups.insert w.key bucket
      if bucket.size > best.2.size then best := (w.key,bucket)
  guard (!best.2.isEmpty)
  let bits := if best.2.size == 1 then 0 else (best.2.size-1).log2+1
  return ⟨bits,best.1,best.2.toList,enc.reverse,dec.reverse⟩

/-- In particular, a failing path which never reached the edit site blocks a
    sufficiency claim. The proof checks the same executions independently. -/
def Requirements.complete (w : Requirements) (p : Program) (names : List String) (view : Lens)
    (start : List Int → State) (rows : List Row) (limits : Limits) : Bool :=
  Channel.coversAll p names view start rows w.bits w.encoder w.decoder limits.arity (limits.depth+1)

def requirementsClaim (w : Requirements) : String :=
  "def Claim (p : Program) : Prop :=\n" ++
  "  MinimumBits p editable boundary (fun xs => (entry (xs,0)).1) inputs " ++
  toString w.bits ++ "\nend App\n"

def requirementsProof (w : Requirements) (limits : Limits) : String :=
  "import Spec\nimport Theseus.Repairability.Requirements\n\n" ++
  "namespace App\nopen Theseus.Repairability\n" ++
  "set_option maxRecDepth 30000\nset_option maxHeartbeats 80000000\n" ++
  "def encoder : Encoding := " ++ reprStr w.encoder ++ "\n" ++
  "def decoder : Decoding := " ++ reprStr w.decoder ++ "\n" ++
  "def witnesses : List Route := " ++ reprStr w.clique ++ "\n" ++
  "theorem result : Claim program := by\n" ++
  "  apply Channel.minimum program editable boundary (fun xs => (entry (xs,0)).1) inputs " ++
  toString w.bits ++ " encoder decoder " ++ toString limits.arity ++ " " ++
  toString (limits.depth+1) ++ " " ++ reprStr w.key ++ " witnesses\n" ++
  "  · intro o; rfl\n  · run_tac Theseus.closeKernelEq `coverage\n" ++
  "  · decide +kernel\n  · decide +kernel\n  · decide +kernel\n" ++
  "  · intro n\n    run_tac Theseus.closeKernelEq `paths\nend App\n"

end Theseus.Repairability
