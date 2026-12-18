import Theseus.Ledger

/-! Binding arbitrarily many value or reference parameters at call
entry preserves all earlier blocks and the caller's scope suffix. -/

namespace Theseus.Ledger
open Memory

variable {p : Program} {m out : Memory} {k : Code} {vs : Stack}
  {id name : String} {v : Value} {i : Nat} {x : Block}

theorem bind_ok {α β : Type} {a : Except Fault α} {f : α → Except Fault β} {y : β}
    (h : (a >>= f) = .ok y) : ∃ z, a = .ok z ∧ f z = .ok y := by
  cases a with
  | error => contradiction
  | ok v => exact ⟨v,rfl,h⟩

structure Caller (m n : Memory) : Prop where
  earlier : ∀ {i : Nat} {x : Block}, m.blocks[i]? = some (some x) → n.blocks[i]? = some (some x)
  scopes : ∃ s, n.scopes = s :: m.scopes

private def binding (s : List Scope) (a : Memory) : Prop :=
  ∃ t, a.scopes = t :: s

private theorem keep_name {a : Addr} {owns : Bool} {tail : List Scope} {s : Scope}
    {bs : Array (Option Block)} (ht : bs[i]? = some (some x))
    (h : Except.ok (ε := Fault) ({ blocks := bs, scopes :=
          {s with names := (id,a) :: s.names, owned := if owns then a.block :: s.owned else s.owned}
          :: tail } : Memory) = .ok out) :
    binding tail out ∧ out.blocks[i]? = some (some x) := by
  cases h; exact ⟨⟨_,rfl⟩,ht⟩

private theorem keep_reserve {s : List Scope} {size : Nat} {vs : List Value} {fill : Value}
    {ty : Option Ty} {a : Addr} (sc : binding s m) (ht : m.blocks[i]? = some (some x))
    (h : m.reserve .auto size vs fill ty = .ok (out,a)) :
    binding s out ∧ out.blocks[i]? = some (some x) := by
  simp only [Memory.reserve] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases h
      obtain ⟨lt,found⟩ := Array.getElem?_eq_some_iff.mp ht
      exact ⟨sc,(Array.getElem?_push_lt lt).trans (congrArg some found)⟩

private theorem keep_bind {isRef : Bool} {ty : Option Ty} {s : List Scope}
    (sc : binding s m) (ht : m.blocks[i]? = some (some x))
    (h : m.bind id isRef v ty = .ok out) :
    binding s out ∧ out.blocks[i]? = some (some x) := by
  unfold Memory.bind at h
  split at h
  · split at h
    · rename_i a
      obtain ⟨_,_,hn⟩ := bind_ok h
      obtain ⟨t,eq⟩ := sc
      cases m; cases eq
      exact keep_name (id := id) (a := a) (s := t) (owns := false) ht hn
    · contradiction
  · obtain ⟨⟨n,a⟩,hr,hn⟩ := bind_ok h
    obtain ⟨sc,ht⟩ := keep_reserve sc ht hr
    obtain ⟨t,eq⟩ := sc
    cases n; cases eq
    exact keep_name (id := id) (a := a) (s := t) (owns := true) ht hn

private theorem keep_param {s : List Scope} {q : Param}
    (sc : binding s m) (ht : m.blocks[i]? = some (some x))
    (h : bindParam m q v = .ok out) :
    binding s out ∧ out.blocks[i]? = some (some x) := by
  unfold bindParam at h
  split at h
  · exact keep_bind sc ht h
  split at h <;> try exact keep_bind sc ht h
  split at h
  · unfold Memory.array at h
    obtain ⟨⟨n,a⟩,hr,hn⟩ := bind_ok h
    obtain ⟨sc,ht⟩ := keep_reserve sc ht hr
    obtain ⟨t,eq⟩ := sc
    cases n; cases eq
    exact keep_name (id := q.id) (a := a) (s := t) (owns := true) ht hn
  · contradiction

private theorem keep_all {xs : List (Param × Value)} {n : Memory} (pre : Caller m n)
    (h : xs.foldlM (fun a (p,v) => bindParam a p v) n = .ok out)
    (has : m.blocks[i]? = some (some x)) : Caller m out := by
  induction xs generalizing n with
  | nil => cases h; exact pre
  | cons pair xs ih =>
    obtain ⟨p,v⟩ := pair
    obtain ⟨next,bind,rest⟩ := bind_ok h
    exact ih ⟨fun ht => (keep_param pre.scopes (pre.earlier ht) bind).2,
      (keep_param pre.scopes (pre.earlier has) bind).1⟩ rest

theorem caller {args setup t}
    (h : enterFunction p name args k vs m setup = .ok t)
    (has : m.blocks[i]? = some (some x)) :
    ∃ code out, t = .live code vs out ∧ Caller m out := by
  unfold enterFunction at h
  split at h
  · dsimp only at h
    split at h
    · contradiction
    split at h
    · split at h
      · split at h
        · obtain ⟨_,_,more⟩ := bind_ok h
          obtain ⟨n,params,eq⟩ := bind_ok more
          cases eq
          exact ⟨_,_,rfl,keep_all (n := m.enter) ⟨fun ht => ht,_,rfl⟩ params has⟩
        · obtain ⟨n,params,eq⟩ := bind_ok h
          cases eq
          exact ⟨_,_,rfl,keep_all (n := m.enter) ⟨fun ht => ht,_,rfl⟩ params has⟩
      · obtain ⟨n,params,eq⟩ := bind_ok h
        cases eq
        exact ⟨_,_,rfl,keep_all (n := m.enter) ⟨fun ht => ht,_,rfl⟩ params has⟩
    · contradiction
  · contradiction

end Theseus.Ledger
