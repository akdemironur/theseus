import Theseus.Framework.Saturate

/-!
Optional finite equality saturation. Each registered subterm points
directly at its current class representative and keeps an expansion
of that equality. Root equations and congruences are proposed in a
fixed order. Canonicalizing a child registers the new parent, which
can expose further equations. Each merge retains the target class,
updates all paths and starts another scan. A fixed point is mandatory.

Neither class membership nor the optimizer can discharge a goal. Export
a proof and reconstruct its edges using Saturate.Proof.replay alone.
-/
namespace Theseus.Framework.Saturate.Graph

structure Entry where
  (term leader : Tree)
  path : Option Proof
  deriving Repr

structure Graph where
  members : List Entry := []
  edges : List Proof := []
  deriving Repr

private def Graph.find (g : Graph) (term : Tree) : Entry :=
  (g.members.find? (fun e => decide (e.term = term))).getD ⟨term,term,none⟩

private def Graph.add (g : Graph) (term : Tree) : Graph :=
  if g.members.any (fun e => decide (e.term = term)) then g else
    {g with members := g.members ++ [⟨term,term,none⟩]}

private def register (g : Graph) : Tree → Graph
  | t@(.join a b) => register (register (g.add t) a) b
  | t@(.outer a) | t@(.cons a) => register (g.add t) a
  | t => g.add t

private def thenPath (p q : Option Proof) : Option Proof :=
  match p,q with
  | some l, some r => some (.via l r)
  | _, none => p
  | none, _ => q

private def route (g : Graph) (a b : Tree) : Option Proof :=
  let l := g.find a
  let r := g.find b
  if l.leader = r.leader then thenPath l.path (r.path.map .back) else none

def merge (g : Graph) (a b : Tree) (proof : Proof) : Graph :=
  let full := register (register g a) b
  let left := full.find a
  let right := full.find b
  let cross := thenPath (left.path.map .back) (thenPath (some proof) right.path)
  let members := full.members.map fun e =>
    if e.leader = left.leader then
      {e with leader := right.leader, path := thenPath e.path cross}
    else e
  ⟨members,proof :: g.edges⟩

private def lift (g : Graph) (frame : Frame) (child : Tree) : List Proof :=
  ((g.find child).path.map (Proof.congr frame)).toList

private def actions (g : Graph) (t : Tree) : List Proof :=
  .law t :: (match t with
    | .join l r => lift g (.left r) l ++ lift g (.right l) r
    | .outer e => lift g .outer e
    | .cons e => lift g .cons e
    | _ => [])

private def candidate (k : Island) (g : Graph) : Option Graph :=
  let canonical := g.members.filter (fun e => e.path.isNone)
  let others := g.members.filter (fun e => e.path.isSome)
  (canonical ++ others).findSome? fun e =>
    (actions g e.term).findSome? fun proof => do
      let (a,b) ← proof.run k
      guard ((g.find a).leader ≠ (g.find b).leader)
      return merge g a b proof

def saturate (k : Island) (g : Graph) (fuel : Nat) : Option Graph := do
  guard (g.members.length ≤ 128)
  match candidate k g with
  | none => some g
  | some more => match fuel with
    | 0 => none
    | n+1 => saturate k more n

def start (a b : Tree) := register (register {} a) b

def Graph.classes (g : Graph) := (g.members.filter (fun e => e.path.isNone)).length

def Graph.checked (k : Island) (g : Graph) : Bool :=
  g.members.all (fun e => match e.path with
    | none => decide (e.term = e.leader)
    | some t => t.check k e.term e.leader) &&
  g.edges.all (fun t => match t.run k with
    | none => false
    | some (a,b) => t.check k a b)

structure Result where
  (nodes classes merged : Nat)
  certificate : Proof
  deriving Repr, DecidableEq

def propose (k : Island) (a b : Tree) : Option Result :=
  if a.size + b.size ≤ 128 then
    match saturate k (start a b) 64 with
    | some g =>
      if g.checked k then
        match route g a b with
        | some t =>
          if t.check k a b then some ⟨g.members.length,g.classes,g.edges.length,t⟩ else none
        | none => none
      else none
    | none => none
  else none

def Graph.Sound (k : Island) (g : Graph) :=
  (∀ e ∈ g.members, Equal k e.term e.leader) ∧
  (∀ t ∈ g.edges, ∃ a b, t.run k = some (a,b) ∧ Equal k a b)

theorem Graph.sound {k : Island} {g : Graph} (ok : g.checked k = true) :
    g.Sound k := by
  obtain ⟨paths,edges⟩ := Bool.and_eq_true_iff.mp ok
  constructor
  · intro e mem
    have valid := List.all_eq_true.mp paths e mem
    split at valid
    · rw [of_decide_eq_true valid]
      cases k
      · exact fun _ _ _ _ => rfl
      · exact fun {_} _ _ _ => rfl
    · exact Proof.replay valid
  · intro t mem
    have valid := List.all_eq_true.mp edges t mem
    split at valid
    · contradiction
    · exact ⟨_,_,by assumption,Proof.replay valid⟩

/-- In addition to the extracted equality, account for every edge and
member path in the final graph, including those outside the chosen route. -/
def Witness (k : Island) (a b : Tree) (r : Result) :=
  ∃ g, saturate k (start a b) 64 = some g ∧ g.members.length = r.nodes ∧
    g.classes = r.classes ∧ g.edges.length = r.merged ∧ g.Sound k

theorem witness {k : Island} {a b : Tree} {r : Result} (ok : propose k a b = some r) :
    Witness k a b r := by
  unfold propose at ok
  split at ok
  · split at ok
    · rename_i g reached
      split at ok
      · rename_i checked
        split at ok
        · split at ok
          · cases ok
            exact ⟨g,reached,rfl,rfl,rfl,Graph.sound checked⟩
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · contradiction

end Theseus.Framework.Saturate.Graph
