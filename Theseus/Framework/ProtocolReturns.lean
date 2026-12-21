import Theseus.Framework.ProtocolIdentity

/-! A completed response remains addressable at every later cut.
    Neither the returned value nor the observable output identifies a call. -/
namespace Theseus.Framework.Protocol
open Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X} {ws : Workers O A}
    {t v : Bool} {i j : Nat} {a b : A} {x : X} {h mid tail : Log O A}

/-- Any later prefix preserves the full closed entry. The worker may
    already have overwritten its own output with another operation. -/
theorem returned (trace : Trace c d ws ((h ++ [.ret t i a]) ++ tail) x) :
    ∃ op old z, (replay c d ((h ++ [.ret t i a]) ++ tail)).index t i =
      some (.saved op old a z true) := by
  obtain ⟨op,old,z,_,closed,_⟩ := eventAt (h:=h) (e:=.ret t i a) trace
  have preserved := (prefixLaw (h:=h ++ [.ret t i a]) trace).2.2 t i
  rw [closed] at preserved
  obtain ⟨done,still,last⟩ := preserved.saved
  have eq : done = true := last rfl
  exact ⟨op,old,z,eq ▸ still⟩

/-- Any two responses in order have distinct call keys, even with equal
    answers. The events between them and all subsequent events are arbitrary. -/
theorem distinctReturns
    (trace : Trace c d ws ((((h ++ [.ret t i a]) ++ mid) ++ [.ret v j b]) ++ tail) x) :
    (t,i) ≠ (v,j) := by
  intro same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  let cut := (h ++ [.ret t i a]) ++ mid
  have before := (prefixLaw (h:=cut) (suffix:=[.ret t i b] ++ tail)
    (show Trace c d ws (cut ++ ([.ret t i b] ++ tail)) x by
      rw [← List.append_assoc]
      exact trace)).1
  obtain ⟨_,_,_,closed⟩ := returned (h:=h) (tail:=mid) (t:=t) (i:=i) (a:=a) before
  obtain ⟨_,_,_,pending,_⟩ := eventAt (h:=cut) (e:=.ret t i b) (tail:=tail) trace
  cases closed.symm.trans pending

end Theseus.Framework.Protocol
