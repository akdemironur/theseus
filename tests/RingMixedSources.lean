import Theseus.Library.Ring.MixedSources

namespace Theseus.Library.Ring.Client.Mixed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

-- Fill the single slot from a variable, overwrite from a temporary,
-- reuse the same variable to overwrite again, visit and drain.
def alternating : List Command :=
  [⟨"a",.push 11,some "x"⟩,⟨"b",.push 11,none⟩,⟨"c",.push 11,some "x"⟩,
   ⟨"d",.iterate [11],none⟩,⟨"e",.pop 11,none⟩]

example : alternating.flatMap Command.emit =
    [.exec (.eval (push "a" "a" "d17" "x")),
     .exec (literalPush "b" "b" "d17" 11),
     .exec (.eval (push "c" "c" "d17" "x")),
     .exec (Scan.scan "d"),.eval (pop "e" "d17")] := rfl

example : slots 1 [] alternating = 98 ∧ slots 1 [] alternating ≠ 97 := by decide

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {m : Memory} {n g : Nat} {k : Code} {vs : Stack} {γ : GName} {hist : Logic.Word}
  {Φ : Post} {R : Assertion} {d : Addr}

example (api : API p V A I L) (recover : Recover V A)
    (method : isMethod p unequalName = true) (held : A.held (fresh 1) m)
    (live : V.live (fresh 1).site 1 m) (name : m.lookup "d17" = .ok (.loc (fresh 1).site.loc))
    (arg : m.lookup "x" = .ok (.loc d)) (away : (fresh 1).site.outside d)
    (phase : Object.Ordinary k) (room : m.blocks.size + 98 ≤ 2^31)
    (next : ∀ out h, V.live (fresh 1).site 1 out → A.held (fresh 1) out →
      Changes m out 98 (fun _ => True) →
      heap γ out ∗ V.own (fresh 1).site 1 γ [] ∗ integer γ d g 11 ⊢
        wp p (.live k (.num 11 :: vs) out) h Φ) :
    heap γ m ∗ V.own (fresh 1).site 1 γ [] ∗ integer γ d g 11 ⊢
      wp p (.live (alternating.flatMap Command.emit ++ k) vs m) hist Φ := by
  have lend : integer γ d g 11 ⊢ integer γ d g 11 ∗ (integer γ d g 11 -∗ integer γ d g 11) := by
    iintro T
    iframe T
    iintro T
    iexact T
  have fits : Fits 11 := by unfold Fits; decide
  have args : ∀ t ∈ alternating, Command.Allowed t 1 γ (integer γ d g 11) m := by
    intro t mem
    simp only [alternating,List.mem_cons,List.not_mem_nil,_root_.or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact Command.named fits arg away lend
    · exact Command.direct fits
    · exact Command.named fits arg away lend
    · exact Command.direct trivial
    · exact Command.direct trivial
  have legal : Model.Trace (Model.Law 1) [] (alternating.map Command.op) [] :=
    .cons .push (.cons .push (.cons .push (.cons .iterate (.cons .pop .nil))))
  exact sequence api recover method args legal held live name phase room next

-- A receiver name cannot double as an admissible argument loan.
example {x : Int} (name : m.lookup "d17" = .ok (.loc (fresh n).site.loc)) :
    ¬Command.Allowed ⟨"p",.push x,some "d17"⟩ n γ R m := by
  intro h
  obtain ⟨a,_,lookup,away,_⟩ := h.2 x "d17" (by simp [Command.pick])
  rw [name] at lookup
  cases lookup
  exact away.2.1 rfl

-- The exclusion also applies to any position in the borrowed array.
example {x : Int} (arg : m.lookup "x" = .ok (.loc d))
    (overlap : d.block = (fresh n).site.base.block) :
    ¬Command.Allowed ⟨"p",.push x,some "x"⟩ n γ R m := by
  intro h
  obtain ⟨a,_,lookup,away,_⟩ := h.2 x "x" (by simp [Command.pick])
  rw [arg] at lookup
  cases lookup
  exact away.1 overlap

end Theseus.Library.Ring.Client.Mixed
