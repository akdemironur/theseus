import Theseus.Framework.Cleanup

/-! Consume a checked destructor schedule with a post-state that may
depend on the continuation. A successful cleanup and an exceptional
cleanup enter the same schedule. The exception remains suspended until
the actual expiring instruction consumes the lexical scope. -/
namespace Theseus.Framework.Retirement
open Logic

variable {p : Program} {m out : Memory} {root j : Nat} {d : String} {k rest : Code}
    {vs : Stack} {sc : Scope} {outer : List Scope} {b c : Block}
    {xs : List (String × Value)} {t : State} {w : Word} {ex : ExceptionObject}

def Pair (m : Memory) (j root : Nat) (d : String) :=
  ∃ sc outer, m.scopes = sc :: outer ∧ sc.owned = [j,root] ∧ sc.exits = [(d,.loc ⟨root,0⟩)]

theorem Pair.keep (pair : Pair m j root d) (scopes : out.scopes = m.scopes) : Pair out j root d := by
  obtain ⟨sc,other,eq,more⟩ := pair
  exact ⟨sc,other,scopes.trans eq,more⟩

theorem Pair.order (pair : Pair m j root d)
    (first : m.blocks[j]? = some (some b)) (left : b.phase = .live)
    (second : m.blocks[root]? = some (some c)) (right : c.phase = .live)
    (apart : j ≠ root) :
    m.actions = [("",.loc ⟨j,0⟩),(d,.loc ⟨root,0⟩)] := by
  obtain ⟨sc,other,eq,owned,exits⟩ := pair
  have a : (Value.loc ⟨root,0⟩ == .loc ⟨j,0⟩) = false := by
    change (root == j && (0 : Nat) == 0) = false
    simp [Ne.symm apart]
  have z : (Value.loc ⟨root,0⟩ == .loc ⟨root,0⟩) = true := by
    change (root == root && (0 : Nat) == 0) = true
    simp
  have live (b : Block) (ok : b.phase = .live) :
      (some (some b)).join.any (fun b => b.phase != .ended || b.owedAt.isSome) = true := by
    change (b.phase != .ended || b.owedAt.isSome) = true
    rw [ok]
    rfl
  simp only [Memory.actions,eq,owned,exits,List.filter_cons,first,second,live b left,live c right]
  change Memory.interleaveExits [j,root] [(d,.loc ⟨root,0⟩)] = _
  simp [Memory.interleaveExits,a,z]

def commands (xs : List (String × Value)) :=
  xs.map (fun (d,v) => Instr.destroy d v) ++ [.expire]

theorem normal (order : m.actions = xs) (pending : xs ≠ [])
    (run : Segment p (.live (commands xs ++ k) vs m) t w) :
    Segment p (.live (.leave :: k) vs m) t w := by
  refine Segment.trans (v := []) (t := .live (commands xs ++ k) vs m) (Segment.one ?_ rfl) run
  cases xs with
  | nil => contradiction
  | cons =>
    change [State.live (cleanupCode m ++ k) vs m] = _
    simp [cleanupCode,commands,order]

theorem raised (order : m.actions = xs) (pending : xs ≠ [])
    (next : nextUnwind ex k = .cleanup [.leave] rest)
    (run : Segment p (.live (commands xs ++ .propagate ex :: rest) vs m) t w) :
    Segment p (.live (.propagate ex :: k) vs m) t w := by
  refine Segment.trans (v := []) (t := .live (.leave :: .propagate ex :: rest) vs m)
    (Segment.one ?_ rfl) (normal order pending run)
  change [(dispatch p (.propagate ex) k vs m).2] = _
  simp [dispatch,next]

/-- A destructor may have released all objects already. The final
scope transition must preserve every other block in that case. -/
theorem expire (scopes : m.scopes = sc :: outer)
    (dead : ∀ i ∈ sc.owned, m.blocks[i]? = some none) :
    To p (.live (.expire :: k) vs m) (.live k vs ⟨m.blocks,outer⟩) := by
  have leave : m.leave = ⟨m.blocks,outer⟩ := by
    simp only [Memory.leave,scopes]
    generalize ids : sc.owned = names at dead ⊢
    clear ids
    induction names with
    | nil => rfl
    | cons a names ih =>
      have gone := dead a (by simp)
      have retired : Memory.retire m.blocks.size m.blocks a = m.blocks := by
        cases m.blocks.size <;> simp [Memory.retire,gone]
      simp only [List.foldl_cons,gone,Memory.expire,retired]
      apply ih
      exact fun i h => dead i (by simp [h])
  rw [← leave]
  exact Segment.one rfl rfl

end Theseus.Framework.Retirement
