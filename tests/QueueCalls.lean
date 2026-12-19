import Theseus.Library.Queue.Calls
import Theseus.Library.Queue.Links

/-! Implementation-level checks. Both gather orders below reach the
shared header proof with symbolic stacks, stores and continuations. -/

open Theseus Theseus.Logic Theseus.Logic.Indexed
open Theseus.Library Theseus.Library.Queue Theseus.Library.Circular

variable {m : Memory} {s : Site} {x y : Int} {b c : Block} {g j : Nat}
  {a : Addr} {k : Code} {vs : Stack} {i : Info}

private def single (x : Int) : Buffer Int := ⟨[x],1,0,1⟩

private theorem represents (x : Int) : Represents (single x) 1 [x] :=
  Represents.pack [x] [] (by simp)

example (h : Ready m s (single x)) (ok : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To clientA (.live (.invoke i pushName [0,1] :: k) (.num y :: .ptr s.loc :: vs) m)
      (.live k (.num 0 :: vs) (retired m 2)) :=
  push_full linkA h (represents x) rfl (x := y) rfl ok room

example (h : Ready m s (single x)) (ok : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To clientB (.live (.invoke i pushName [1,0] :: k) (.ptr s.loc :: .num y :: vs) m)
      (.live k (.num 0 :: vs) (retired m 2)) :=
  push_full linkB h (represents x) rfl (x := y) rfl ok room

example (h : Ready m s (single x)) (ok : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (first : Slot m s.base b g .int .live (.num x)) (scalar : b.elements = none)
    (target : Slot m a c j .int .live (.num y)) (outside : s.outside a) :
    To clientB (.live (.invoke i popName [0,1] :: k) (.loc a :: .ptr s.loc :: vs) m)
      (.live k (.num 1 :: vs) (popAfter m s (single x) a c x)) ∧
    Ready (popAfter m s (single x) a c x) s ⟨[x],1,0,0⟩ :=
  ⟨pop_success linkB h (represents x) (by decide) first scalar target outside rfl ok room,
   by simpa [single,Buffer.advance,slot] using h.popped outside c x⟩

example (target : Slot m a c j .int .live (.num y)) :
    Slot (retired m 1) a c j .int .live (.num y) :=
  target.transport (retired_at 1 (Array.getElem?_eq_some_iff.mp target.present).choose)
    target.runtime

example (m : Memory) : retired m 1 ≠ retired m 2 := by
  intro eq
  have := congrArg (fun m : Memory => m.blocks.size) eq
  simp [retired_size] at this
