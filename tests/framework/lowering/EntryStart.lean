import Theseus.Framework.Lower

/-! One source action before Lower.Fn.entry. The source sees a typed actual and
a store. It knows no target program, argument permutation or emitted body. -/
namespace Theseus.Framework.Lower.Entry

inductive Actual (f : Fn) where
  | byValue (kind : f.keyRef = false) (n : Int)
  | byRef (kind : f.keyRef = true) (a : Addr)

variable {f : Fn}

def fresh (f : Fn) (m : Memory) (n : Int) : Memory :=
  let a : Addr := ⟨m.blocks.size, 0⟩
  let b : Block := { storage := .auto, ty := some .int, size := 1, fill := .uninit,
                     cells := Std.TreeMap.ofList [(0,Value.num n)] }
  ⟨m.blocks.push (some b), { names := [(f.arg.id,a)], owned := [a.block] } :: m.scopes⟩

def aliasStore (f : Fn) (m : Memory) (a : Addr) : Memory :=
  { m with scopes := { names := [(f.arg.id,a)] } :: m.scopes }

/-- A reference does not allocate a copy. Binding the reference does not read the field. -/
def prepare (m : Memory) : Actual f → Except Fault Memory
  | .byValue _ n =>
    if m.blocks.size ≥ 2^31 then .error (.unsupported "abstract allocation limit")
    else .ok (fresh f m n)
  | .byRef _ a =>
    match m.element a with
    | .error e => .error e
    | .ok _ => .ok (aliasStore f m a)

def first (site : String) (a : Actual f) (m : Memory) : Config :=
  match prepare m a with
  | .error e => fault site e
  | .ok start => f.entry start

/-- A trace can stop before dispatch, or after that one action and any
finite typed prefix. An initialization failure can only stop at its fault. -/
inductive Point where
  | pending
  | afterBind (s : Config)

inductive FromCall (site : String) (a : Actual f) (m : Memory) : Nat → Point → Prop where
  | zero : FromCall site a m 0 .pending
  | bound : Prefix n (first site a m) t → FromCall site a m (n+1) (.afterBind t)

theorem extend {u v w : Config} {n k : Nat}
    (xs : Prefix n u v) (ys : Prefix k v w) : Prefix (n+k) u w := by
  induction xs with
  | refl => simpa using ys
  | cons e _ ih => rw [Nat.succ_add]; exact .cons e (ih ys)

/-- Binding is deterministic. Every later live point can take either
    order, even if the next point reports a fault. -/
theorem progress {site : String} {a : Actual f} {m : Memory} {n : Nat} {s : Point}
    (path : FromCall site a m n s) :
    match s with
    | .pending => FromCall site a m (n+1) (.afterBind (first site a m))
    | .afterBind (.final _) => True
    | .afterBind (.live pc vs cur) =>
      ∀ ord, FromCall site a m (n+1) (.afterBind (next ord pc vs cur)) := by
  cases path with
  | zero => exact .bound .refl
  | @bound k t body =>
    cases t with
    | final _ => trivial
    | live pc vs cur =>
      intro ord
      exact .bound (extend body (.cons (.take ord) .refl))

theorem failed {site : String} {a : Actual f} {m : Memory} {e : Fault}
    (failure : prepare m a = .error e) {n : Nat} {t : Config}
    (path : FromCall site a m n (.afterBind t)) : n = 1 ∧ t = fault site e := by
  cases path with
  | bound body =>
    rw [first,failure] at body
    cases e <;> cases body with
    | refl => exact ⟨rfl,rfl⟩
    | cons step _ => cases step

end Theseus.Framework.Lower.Entry
