import Theseus.LedgerCall

/-! Parameter binding preserves earlier blocks. Even the implicit-copy
branch of constructor launch cannot change the receiver's generation
or publish the enclosing object. -/

namespace Theseus.Ledger
open Memory

variable {p : Program} {m out : Memory} {k : Code} {vs : Stack}
  {a : Addr} {g : Nat} {v : Value} {x : Block} {t : State}

def Building (m : Memory) (a : Addr) (g : Nat) : Prop :=
  ∃ x, m.blocks[a.block]? = some (some x) ∧ x.phase = .constructing ∧ x.generation = g

private theorem element_found (h : m.element a = .ok x) :
    m.blocks[a.block]? = some (some x) := by
  unfold Memory.element at h
  split at h
  · contradiction
  · rename_i y ok
    split at h
    · cases h
      unfold Memory.storageAt at ok
      split at ok
      · contradiction
      split at ok
      · cases ok; assumption
      · contradiction
    · contradiction

private theorem scalar {z : Addr}
    (pre : Building m a g) (h : m.initScalar z v = .ok out) : Building out a g := by
  obtain ⟨x,hx,ph,gen⟩ := pre
  obtain ⟨y,hy,rest⟩ := bind_ok h
  simp only at rest
  split at rest
  · rename_i ready
    have diff : z.block ≠ a.block := by
      intro eq
      have prior := element_found hy
      rw [eq,hx] at prior
      cases prior
      have := ready.2.2.1
      rw [ph] at this
      contradiction
    cases rest
    exact ⟨_,(Array.getElem?_setIfInBounds_ne diff).trans hx,ph,gen⟩
  · contradiction

private theorem field {f : Param} (pre : Building m a g)
    (simple : f.isRef = false → ∀ n, f.ty ≠ .record n)
    (h : m.initField (.loc a) f v = .ok out) : Building out a g := by
  simp only [Memory.initField] at h
  split at h
  · rename_i ref
    split at h
    · exact (simple (by simpa using ref) _ (by assumption)).elim
    split at h
    · contradiction
    obtain ⟨value,_,rest⟩ := bind_ok h
    split at rest
    · exact scalar pre rest
    · contradiction
  · split at h
    · obtain ⟨_,_,h⟩ := bind_ok h
      obtain ⟨y,hy,rest⟩ := bind_ok h
      split at rest
      · split at rest
        · contradiction
        cases rest
        obtain ⟨x,hx,ph,gen⟩ := pre
        have found := element_found hy
        rw [hx] at found
        cases found
        have lt := (Array.getElem?_eq_some_iff.mp hx).choose
        unfold Building
        dsimp only
        rw [Array.getElem?_setIfInBounds_self_of_lt lt]
        exact ⟨_,rfl,ph,gen⟩
      · contradiction
    · contradiction

private theorem copy_fields {fields : List Param}
    (pre : Building m a g) (h : m.copyRecord fields (.loc a) v = .ok out) : Building out a g := by
  induction fields generalizing m with
  | nil => cases h; exact pre
  | cons f fs ih =>
    obtain ⟨mid,hf,tail⟩ := bind_ok h
    apply ih _ tail
    dsimp only at hf
    split at hf
    · split at hf
      · contradiction
      · rename_i no
        split at hf
        · contradiction
        · obtain ⟨_,_,rest⟩ := bind_ok hf
          split at rest <;> obtain ⟨_,_,set⟩ := bind_ok rest <;>
            exact field pre (fun _ n eq => no n eq) set
    · rename_i ref
      obtain ⟨_,_,rest⟩ := bind_ok hf
      split at rest <;> obtain ⟨_,_,set⟩ := bind_ok rest <;>
        exact field pre (by simp at ref; simp [ref]) set

theorem constructor_frame {i : Info} {ctor : String} {r : Record} {args : Stack}
    (pre : Building m a g)
    (h : constructorBody p i ctor r (.loc a) args vs k m = .ok t) :
    ∃ code out, t = .live code vs out ∧ Building out a g := by
  obtain ⟨setup,_,rest⟩ := bind_ok h
  dsimp only at rest
  split at rest
  all_goals
    split at rest
    · split at rest
      · cases rest; exact ⟨_,_,rfl,pre⟩
      · obtain ⟨out,hout,eq⟩ := bind_ok rest
        cases eq
        exact ⟨_,_,rfl,copy_fields pre hout⟩
      · contradiction
    · obtain ⟨_,_,run⟩ := bind_ok rest
      obtain ⟨x,hx,ph,gen⟩ := pre
      obtain ⟨code,out,rfl,frame⟩ := caller run hx
      exact ⟨code,out,rfl,x,frame.earlier hx,ph,gen⟩

end Theseus.Ledger
