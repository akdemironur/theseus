import Theseus.Logic.Batch

open Theseus Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)

-- A storage ticket and element zero coexist. A second generation cannot
-- grant a second ticket for the same location.
example (a : Addr) (g : Nat) (x : Int) :
    ([(ownerKey a.block, Entry.owner .auto .int 1),(cellKey a, intEntry g x)].map Prod.fst).Nodup := by
  simp [ownerKey,cellKey]

example (a : Addr) (g : Nat) (x : Int) :
    ¬ ([(cellKey a, intEntry g x),(cellKey a, intEntry (g+1) x)].map Prod.fst).Nodup := by
  simp

example (γ : GName) (a : Addr) (g : Nat) (x : Int) :
    tickets γ [(cellKey a, intEntry g x),(cellKey a, intEntry (g+1) x)] ⊢ False := by
  simp only [tickets]
  iintro ⟨A,B,-⟩
  iapply ticket.exclusive $$ [$A $B]
