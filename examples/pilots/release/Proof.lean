import Ownership
import Witness

namespace App
open Theseus Framework Logic Library

def selected := cpp_select% (definition program symbol)

theorem release {a ptr : Addr} {q : Holding} {m : Memory}
    (initial : ready a ptr q m) (i : Info) (k : Code) (order : List Nat) (args rest : Stack)
    (gathered : gather order args = ([.ptr a], rest))
    (phase : dispatchPhase m (.loc a) k = .loc a) :
    ∃ c : Block, m.blocks[ptr.block]? = some (some c) ∧
    ∃ v out, Realizes program (.live (.invoke i symbol order :: k) args m)
      m ptr c.generation q k rest v out := by
  obtain ⟨runtime, room, live, b, c, f, nz, hb, size, ty, active, elems, root, site,
    found, binding, nonnull, hc, bound, pointer, valid, old⟩ := initial
  have slot : MemberSlot m a ptr "UniqueInt" ptrKey b c c.generation (.ptr .int)
      (.ptr (oldPointer q)) :=
    ⟨⟨nz, hb, size, ty, .inl active, elems, root, site, runtime⟩,
      ⟨f, found, binding⟩, ⟨nonnull, hc, bound, pointer, rfl, valid, old, trivial, runtime⟩⟩
  refine ⟨_, hc, _, _, realize live slot.cell ?_⟩
  refine MethodBody.enter selected .none slot.direct rfl rfl (.inl active) trivial
    gathered phase (by simp [Method.Arg.cost]; omega) ?_
  refine MethodBody.saveField slot trivial (by decide) (by simp [Method.Arg.cost]; omega) ?_
  refine MethodBody.writeField slot trivial (by simp [PrivatePointer.free]) (MethodBody.nullValue rfl) ?_
  exact MethodBody.savedValue (m := Indexed.put m ptr c (.ptr .null)) runtime rfl

theorem result : Claim program := by
  refine ⟨rfl, Witness.allInputs, ?_⟩
  intro a ptr q m initial i k order args rest gathered phase
  obtain ⟨_, _, v, out, run⟩ := release initial i k order args rest gathered phase
  exact ⟨v, out, run.sound⟩

namespace Witness

def call (m out : Memory) (v : Addr) :=
  Behavior.MustReach program
    (.live [.invoke ⟨.ptr .int, .prvalue, "call"⟩ symbol [0]] [.ptr self] m)
    (.live [] [.ptr v] out) (fun x y => RollbackTrace.observe x y = [])

-- Exercise both null and live handles. Reuse the actual output store,
-- including its two expired slots, as the next input.
theorem twice (x : Option Contents) :
    ∃ mid out, call (caller x) mid (oldPointer (holding x)) ∧
      call mid out .null ∧ out.blocks[3]? = (caller x).blocks[3]? ∧
      out.blocks[5]? = (caller x).blocks[5]? := by
  let site : Info := ⟨.ptr .int, .prvalue, "call"⟩
  obtain ⟨_, mid, ⟨rfl, _, m₁, set₁, rfl⟩, first⟩ :=
    result.2.2 _ _ _ _ (valid x) site [] [0] [.ptr self] [] rfl rfl
  let cleared := member 1 .null
  let inter : Memory := {blocks := #[none, some (header ptr), some cleared, x.map allocation,
    some (header ⟨5, 0⟩), some (member 4 .null), none, none]}
  have firstClear : (caller x).write (.loc ptr) (.ptr .null) =
      .ok {caller x with blocks := (caller x).blocks.setIfInBounds 2 (some cleared)} := rfl
  rw [firstClear] at set₁
  cases set₁
  have valid₂ : ready self ptr none inter := by
    exact ⟨rfl, by change 8 + 2 ≤ 2^31; decide, trivial, header ptr, cleared, _,
      by decide, rfl, Nat.zero_lt_one, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by decide, rfl, Nat.zero_lt_one, rfl, rfl, rfl⟩
  obtain ⟨_, out, ⟨rfl, _, m₂, set₂, rfl⟩, second⟩ :=
    result.2.2 _ _ _ _ valid₂ site [] [0] [.ptr self] [] rfl rfl
  have secondClear : inter.write (.loc ptr) (.ptr .null) = .ok inter := rfl
  rw [secondClear] at set₂
  cases set₂
  exact ⟨inter, _, first, second, rfl, rfl⟩

end Witness
end App
