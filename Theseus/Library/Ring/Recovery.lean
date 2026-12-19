import Theseus.Library.Ring.RecoveryContract
import Theseus.Library.Ring.Attachment

/-! Reestablish pure liveness after unrelated temporary destruction.
The attachment determines every private shape, including the type
and identity of the overlapped member. -/
namespace Theseus.Library.Ring

theorem recover : Recover concrete attached := by
  intro f m n h range pos limit
  change Held f m at h
  obtain ⟨a,header⟩ := h.header
  obtain ⟨b,popper⟩ := h.popper
  have receiver : Receiver m f.site.loc {f.header .live with cells := a} ringName :=
    ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt h.borrowed),header,Nat.zero_lt_one,rfl,rfl,rfl,rfl,range.runtime⟩
  have pop : Receiver m f.site.popper {f.popper .live true with cells := b} popperName :=
    ⟨Nat.succ_ne_zero _,popper,Nat.zero_lt_one,rfl,rfl,rfl,rfl,range.runtime⟩
  refine ⟨⟨_,_,⟨⟨receiver,rfl,?_,?_⟩,?_,?_⟩,?_,pop,rfl⟩,range,pos,limit⟩
  · exact ⟨Field.used.binding f,rfl,rfl⟩
  · exact ⟨Field.limit.binding f,rfl,rfl⟩
  · exact ⟨Field.front.binding f,rfl,rfl⟩
  · exact ⟨Field.data.binding f,rfl,rfl⟩
  · exact ⟨⟨popperId,false,some f.site.popper,0⟩,rfl,rfl⟩

end Theseus.Library.Ring
