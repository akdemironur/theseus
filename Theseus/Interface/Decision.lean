import Std

/-! An exact decision procedure for finite, shared, adaptive choices. The two
children of a split may query the same key again. No ordering or disjointness
assumption is made. Simplifying a dead branch avoids enumerating its keys. -/
namespace Theseus.Interface

abbrev Key := Nat × List Int
abbrev Strategy := Key → Bool

inductive Condition where
  | lit (b : Bool)
  | ask (k : Key) (yes no : Condition)
  | both (a b : Condition)
  deriving Repr

namespace Condition

def eval (d : Strategy) : Condition → Bool
  | .lit b => b
  | .ask k x y => if d k then x.eval d else y.eval d
  | .both x y => x.eval d && y.eval d

def keys : Condition → List Key
  | .lit _ => []
  | .ask k x y => k :: (x.keys ++ y.keys)
  | .both x y => x.keys ++ y.keys

def conj : Condition → Condition → Condition
  | .lit false, _ | _, .lit false => .lit false
  | .lit true, x | x, .lit true => x
  | x, y => .both x y

@[simp] theorem eval_conj (d : Strategy) (x y : Condition) :
    (conj x y).eval d = (x.eval d && y.eval d) := by
  cases x <;> cases y <;> simp [conj,eval] <;> split <;> simp_all [eval]

def fixKey (k : Key) (b : Bool) : Condition → Condition
  | .lit c => .lit c
  | .ask i x y =>
    if k == i then
      if b then x.fixKey k b else y.fixKey k b
    else .ask i (x.fixKey k b) (y.fixKey k b)
  | .both x y => conj (x.fixKey k b) (y.fixKey k b)

def setKey (d : Strategy) (k : Key) (b : Bool) : Strategy :=
  fun i => if k == i then b else d i

theorem specialization (f : Condition) (d : Strategy) (k : Key) (b : Bool) :
    (f.fixKey k b).eval d = f.eval (setKey d k b) := by
  induction f with
  | lit => rfl
  | both x y hx hy => simp [fixKey,eval,hx,hy]
  | ask i x y hx hy =>
    by_cases eq : k = i <;> cases b <;> simp_all [fixKey,eval,setKey]

/-- Replay a strategy as an ordered list of bindings, outermost first. -/
abbrev Table := List (Key × Bool)
def read : Table → Strategy
  | [] => fun _ => false
  | (k,b) :: rest => setKey (read rest) k b

/-- No split required once the residual condition has become constant. -/
def solve : List Key → Condition → Option Table
  | [], f => if f.eval (read []) then some [] else none
  | _ :: _, .lit b => if b then some [] else none
  | k :: ks, f =>
    match solve ks (f.fixKey k true) with
    | some t => some ((k,true) :: t)
    | none => (solve ks (f.fixKey k false)).map ((k,false) :: ·)

private theorem step (k : Key) (ks : List Key) (f : Condition)
    (h : ∀ b, f ≠ .lit b) :
    solve (k :: ks) f =
      match solve ks (f.fixKey k true) with
      | some t => some ((k,true) :: t)
      | none => (solve ks (f.fixKey k false)).map ((k,false) :: ·) := by
  cases f with
  | lit b => exact False.elim (h b rfl)
  | _ => rfl

theorem sound {t : Table} {ks : List Key} {f : Condition}
    (ok : solve ks f = some t) : f.eval (read t) = true := by
  induction ks generalizing f t with
  | nil => simp only [solve] at ok; split at ok <;> simp_all
  | cons k ks ih =>
    by_cases h : ∃ b, f = .lit b
    · obtain ⟨b,rfl⟩ := h
      cases b <;> simp_all [solve,eval]
    rw [step k ks f (fun b e => h ⟨b,e⟩)] at ok
    split at ok
    · rename_i t' eq
      cases ok
      exact (specialization f (read t') k true).symm.trans (ih eq)
    · obtain ⟨t',eq,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact (specialization f (read t') k false).symm.trans (ih eq)

private theorem depends (f : Condition) (d e : Strategy)
    (eq : ∀ i ∈ f.keys, d i = e i) : f.eval d = f.eval e := by
  induction f with
  | lit => rfl
  | ask k x y hx hy =>
    simp only [keys, List.mem_cons,List.mem_append] at eq
    rw [eval,eval,eq k (.inl rfl),hx (fun i h => eq i (.inr (.inl h))),
        hy (fun i h => eq i (.inr (.inr h)))]
  | both x y hx hy =>
    simp only [keys,List.mem_append] at eq
    rw [eval,eval,hx (fun i h => eq i (.inl h)),hy (fun i h => eq i (.inr h))]

private theorem exhaustive (ks : List Key) (f : Condition) (d : Strategy)
    (can : f.eval d = true) (outside : ∀ k, k ∉ ks → d k = false) :
    ∃ t, solve ks f = some t := by
  induction ks generalizing f d with
  | nil =>
    have eq : d = read [] := funext fun i => outside i (by simp)
    simp [solve, ← eq, can]
  | cons k ks ih =>
    by_cases h : ∃ b, f = .lit b
    · obtain ⟨b,rfl⟩ := h
      simp [eval] at can
      simp [can,solve]
    let e := setKey d k false
    have same : setKey e k (d k) = d := by
      funext i
      by_cases eq : k = i <;> simp [setKey,e,eq]
    have other (i) (hi : i ∉ ks) : e i = false := by
      by_cases eq : k = i
      · simp [e,setKey,eq]
      · simp [e,setKey,eq,outside i (by simp [Ne.symm eq,hi])]
    obtain ⟨t,found⟩ := ih (f.fixKey k (d k)) e (by rw [specialization,same,can]) other
    rw [step k ks f (fun b eq => h ⟨b,eq⟩)]
    cases b : d k <;> rw [b] at found
    · split <;> simp [found]
    · simp [found]

def search (f : Condition) := solve f.keys.eraseDups f

theorem exactSearch (f : Condition) :
    f.search.isSome = true ↔ ∃ d, f.eval d = true := by
  constructor
  · intro h
    obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp h
    exact ⟨read t,sound ok⟩
  · rintro ⟨d,ok⟩
    let e : Strategy := fun i => if i ∈ f.keys then d i else false
    have eq := depends f d e (fun i h => by simp [e,h])
    exact Option.isSome_iff_exists.mpr
      (exhaustive _ _ e (eq.symm.trans ok) (by intro i hi; simp_all [e]))

end Condition
end Theseus.Interface
