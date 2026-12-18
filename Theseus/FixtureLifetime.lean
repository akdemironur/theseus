import Theseus.FixtureSafety
import Theseus.CoreLifetime

/-! Instantiate the interval results at an actual common cut of all
three positive translations. We split at the saved pointer, before
explicit destruction. No program-counter or reduction bound is needed. -/
namespace Theseus.Fixture

private theorem address_result {r s : State} (h : probe r s = some (.address tag)) :
    ∃ k vs m, s = .live k (.ptr tag :: vs) m := by
  unfold probe at h
  split at h
  · split at h <;> cases h
  · split at h <;> cases h
  · cases h
  · cases h
  · cases h; exact ⟨_,_,_,rfl⟩
  · split at h
    · unfold savedRead at h
      split at h
      · split at h <;> cases h
      · contradiction
    · contradiction
  · split at h <;> cases h
  · contradiction

def savedPrefix := fresh x 1 ++ fresh y 2 ++ [.address tag]

def original (t : Tree) : Ledger.Root :=
  ⟨t.rootTicket 0,.live,[t.branchTicket 0,t.gateTicket 0,t.markerTicket 0]⟩

/-- Both trees, the exact member stacks and the reverse lexical order
are available at one reachable cut. A normal suffix must dispatch y
before x and traverse x's complete replacement protocol. -/
def BothOwned (p : Program) (w : List Fact) (o : Outcome) : Prop :=
  ∃ s b tail, w = savedPrefix ++ tail ∧ Walk p (initial p) savedPrefix s ∧
    Walk p s tail (.final o) ∧ CoreLife.Guarantees p (ledger savedPrefix) s b ∧
    b.roots = [original y,original x] ∧
    (∃ k vs m, s = .live k (.ptr tag :: vs) m ∧ Owned.Forest m ∧
      Owned.Roster m (original y) ∧ Owned.Roster m (original x) ∧
      [(original y).slot,(original x).slot].Sublist (Ledger.exits m)) ∧
    ∀ n, o = .normal n →
      [(original y).slot,(original x).slot].Sublist
        (((ledger tail).filterMap Ledger.Event.dispatch).map Ledger.ticketSlot) ∧
      ∃ mid post g, ledger tail = mid ++ Ledger.Event.automatic (x.rootTicket g) :: post ∧
        Ledger.Protocol x.root 0 .live (mid.filter (Ledger.rootEvent x.root)) g .live

private theorem both {p : Program} {w tail : List Fact} {o : Outcome}
    (a : CoreLife.Accepted p) (path : Walk p (initial p) w (.final o))
    (eq : w = savedPrefix ++ tail) : BothOwned p w o := by
  obtain ⟨r,s,left,pre,edge,addr,post,whole⟩ := path.cut_probe
    (pre := fresh x 1 ++ fresh y 2) (f := .address tag) (post := tail) rfl
    (by rw [eq,savedPrefix,List.append_assoc]; rfl)
  have reached : Walk p (initial p) savedPrefix s := by
    have part : Walk p r (observe r s) s := by simpa using Walk.cons edge Walk.refl
    have h := pre.trans part
    rw [← List.append_assoc] at whole
    rw [List.append_cancel_right (whole.symm.trans eq)] at h
    exact h
  obtain ⟨b,guard⟩ := a.guarantees reached.erase
  have roots : b.roots = [original y,original x] := by
    have fixed : Ledger.replay Ledger.empty (ledger savedPrefix) =
        some {roots := [original y,original x]} := by decide +kernel
    unfold ledger at fixed
    rw [guard.current.history] at fixed
    cases fixed; rfl
  refine ⟨s,b,tail,eq,reached,post,guard,roots,?_,?_⟩
  · obtain ⟨k,vs,m,rfl⟩ := address_result addr
    obtain ⟨forest,pres,_,ro,_⟩ := guard.current.current
    have reg := (List.sublist_append_right _ (b.roots.map Ledger.Root.slot)).trans
      pres.registered
    rw [roots] at reg
    unfold Owned.Rosters at ro
    rw [roots] at ro
    exact ⟨k,vs,m,rfl,forest,ro _ (.head _),ro _ (.tail _ (.head _)),reg⟩
  rintro n rfl
  obtain ⟨slots,_,trees⟩ := guard.normal post.erase
  rw [roots] at slots trees
  exact ⟨slots,(trees (original x) (.tail _ (.head _))).2⟩

def afterSaved := [.life (.explicit x.root 0)] ++ destruct x 0 1

def directSuffix := afterSaved ++ launch 1 true 3 4 ++ success 1 3 true

def rollbackSuffix := afterSaved ++ launch 1 false 4 3 ++ install x 1 4 ++
    [.raised 7,.life (.retired x.gate 1),.life (.automatic (x.markerTicket 1)),.marker x.marker 4]

theorem retry_both {w o} (path : Walk retry (initial retry) w (.final o)) :
    BothOwned retry w o := by
  rcases (retry_exact w o).mp path with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact both (tail := directSuffix) retry_verified.accepted path rfl
  · exact both (tail := rollbackSuffix ++ retire x 1 ++ launch 2 true 5 0 ++ success 2 5 true)
      retry_verified.accepted path rfl

theorem ordered_both {w o} (path : Walk ordered (initial ordered) w (.final o)) :
    BothOwned ordered w o := by
  obtain ⟨rfl,rfl⟩ := (ordered_exact w o).mp path
  exact both (tail := directSuffix) ordered_verified.accepted path rfl

theorem escape_both {w o} (path : Walk escape (initial escape) w (.final o)) :
    BothOwned escape w o := by
  rcases (escape_exact w o).mp path with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact both (tail := directSuffix) escape_verified.accepted path rfl
  · exact both (tail := rollbackSuffix ++ [.escaping 8 reason]) escape_verified.accepted path rfl

end Theseus.Fixture
