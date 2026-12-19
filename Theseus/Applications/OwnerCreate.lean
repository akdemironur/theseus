import Theseus.Applications.OwnerNested
import Theseus.Applications.OwnerLifetime
import Theseus.Framework.PublishMode

noncomputable section
namespace Theseus.Applications.Owner
open Logic Logic.Indexed Library Library.Unique Framework Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program}

theorem adopt (link : Header.Linked library p) : Adopt p representation := by
  intro γ f m i h k vs pending ty target room
  have post := createdAt pending (targetOf h) 2
  have ok := readyAt pending target 2
  have path : (place f).Publish p adoptName i [ptr (targetOf h)] m m
      (ptr (targetOf h)) 2 k vs := by
    have dest := reserve pending
    rw [addressValue]
    cpp_publish link dest using (Method.Arg.pointer _ (baseAddress (targetOf h))) spending 0
  apply framedUpdate (exit := .fall) path (handle.create pending post ok)
  · cpp_spatial
  · dsimp only [created,Unique.View.own,representation]
    cpp_gather
    exact ⟨rfl,rfl,post,ok.layout,ok.target⟩

theorem empty (link : Header.Linked library p) : Empty p representation := by
  intro γ f m i k vs pending ty room
  have post := createdAt pending none 1
  have ok := readyAt pending (q := none) trivial 1
  have path : (place f).Publish p emptyName i [] m m (ptr none) 1 k vs := by
    have dest := reserve pending
    cpp_publish link dest using Method.Arg.none spending 0
  apply framedUpdate (exit := .fall) path (handle.create pending post ok)
  · cpp_spatial
  · dsimp only [created,Unique.View.own,representation,asset,targetOf,Option.map_none]
    cpp_gather
    exact ⟨rfl,rfl,post,ok.layout,ok.target⟩

theorem move (link : Header.Linked library p) : Move p representation := by
  intro γ f m s i h k vs pending ty valid prior ordinary room
  have read : heap γ m ∗ (reservation γ f ∗ representation.own γ s h) ⊢ ⌜Ready m s (targetOf h)⌝ := by
    iintro ⟨W,-,R⟩
    iapply inspect valid $$ [$W $R]
  apply Rule.inspect read
  intro src
  obtain ⟨post,new,old⟩ := withWrite pending src prior
  have change := handle.create_move (γ := γ) pending src.layout prior post new old
  let q := targetOf h
  have path : (place f).Publish p moveName i [.loc s.loc] m
      (update m s q none) (ptr q) 3 k vs := by
    have dest := reserve pending
    have apart : f.bs.size ≠ s.root := Nat.ne_of_gt (Nat.lt_trans src.layout.before prior)
    have ne : s.member ≠ f.bs.size := Nat.ne_of_lt prior
    have active := staged pending src prior
    have receiver := (pointer active).direct
    have call := releaseIn link active
    unfold update at call
    rw [dest.commute src.cell ne,addressValue (targetOf h)] at call
    have after := dest.keep src.cell ne (ptr none)
    rw [addressValue q]
    cpp_publish link dest using (Method.Arg.record _ cls s.loc) spending 2
  apply framedUpdate (exit := .fall) path change
  · dsimp only [Unique.View.own,representation]
    cpp_spatial
  · dsimp only [Unique.View.own,representation,targetOf,Option.map_none,asset]
    cpp_gather
    exact ⟨rfl,rfl,post,⟨new.layout,new.target⟩,old.layout,old.target⟩

end Theseus.Applications.Owner
