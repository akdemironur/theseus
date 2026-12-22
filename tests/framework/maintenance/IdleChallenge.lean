import IdleNarrow
import IdleWide
import WideClient

namespace OwnerReset.Idle
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed

variable {p : Program}

theorem stale (selected : Selected p) (a : Replay.Args) :
    ¬ Framework.Revalidate.Plan.Matches (Replay.world a p) (Replay.prior a) := by
  intro now
  have bad : some action = some OwnerDestroy.dropB.fn :=
    Eq.trans (Eq.symm selected) (Replay.destructor now).first
  cases bad

def site : Unique.Site := ⟨"receiver",2,3⟩
def store : Memory :=
  {blocks := #[none,some (Wide.Client.allocation 23),some ((OwnerDestroy.cell site).header .live),
    some (site.image (some 1))]}

theorem supported : OwnerDestroy.Ready store site (some 1) :=
  ⟨by decide,by decide,rfl,
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    Wide.Client.allocation 23,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem wideSupported : Wide.Ready Wide.Client.store Wide.Client.site (some 1) :=
  ⟨by decide,rfl,⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    ⟨by decide,rfl,by decide,rfl,rfl,rfl,rfl,trivial,rfl⟩,
    Wide.Client.allocation 23,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

def Witness (p : Program) (m : Memory) (root : Addr) (cost : Nat) :=
  ∃ out, Segment p
    (.live [.invoke ⟨.void,.prvalue,"reset"⟩ reset.key [0,1]] [.ptr .null,.ptr root] m)
    (.live [] [.unit] out) (Replay.word m) ∧
    out.blocks.size = m.blocks.size + cost ∧ Unique.Target out (some 1) ∧
    ∀ n W, ¬Unique.Post m out n W (some 1)

theorem small {loc : Relocated.Labels} {ss : List Stmt}
    (src : Relocated.Checked p loc ss) (selected : Selected p) : Witness p store site.loc 7 := by
  refine ⟨output store site (some 1),narrow src selected supported rfl (fun _ _ => rfl) (by decide),
    rfl,(retained supported).1,?_⟩
  exact fun _ _ falsePost => (retained supported).2 (falsePost.freed 1 rfl)

theorem large {loc : Wide.Labels} {ss : List Stmt}
    (src : Wide.Checked p loc ss) (selected : Selected p) :
    Witness p Wide.Client.store Wide.Client.site.loc 8 := by
  refine ⟨Wide.idleOutput Wide.Client.store Wide.Client.site (some 1),
    src.idle selected wideSupported rfl (fun _ _ => rfl) (by decide),
    rfl,(Wide.retained wideSupported).1,?_⟩
  exact fun _ _ falsePost => (Wide.retained wideSupported).2 (falsePost.freed 1 rfl)

#print axioms stale
#print axioms small
#print axioms large
end OwnerReset.Idle
