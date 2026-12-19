import Theseus.Framework.Automatic.PublicClass

/-! Transfer already proved local laws to an interface whose bindings
embed into the inventory used to prove the implementation. -/
noncomputable section
namespace Theseus.Framework.Automatic.Table.Inclusion
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)
variable {α β : Type} {T : Table α} {S : Table β} {f : α → β}
  {old new : List α} {m out : Memory} {a b : α} {n cost : Nat} {p : Program}
  {s : Stmt} {e : Expr} {v : Value} {key : String}

theorem inward (h : Inclusion T S f) (change : Patch S.book (old.map f) (new.map f) m out cost) :
    Patch T.book old new m out cost := by
  refine ⟨?_,change.size,fun j lt away => change.idle j lt (mt h.owns.mp away),?_,?_⟩
  · intro x hx
    exact Eq.mp (h.valid out x) (change.live (f x) (List.mem_map_of_mem hx))
  · exact fun _ owned => (change.paid _ (h.owns.mpr owned)).imp_left h.owns.mp
  · exact fun _ _ ge live => h.owns.mp (change.added _ _ ge live)

theorem introduce (h : Inclusion T S f) (start : S.Introduction p n s (f a) cost) :
    T.Introduction p n s a cost := by
  intro m sc rest γ k scopes size zero rt keep ordinary
  refine Rule.consequence (start γ k scopes size zero rt keep ordinary) .rfl ?_
  intro exit out events
  rw [h.extend]
  iintro ⟨%facts,A⟩
  obtain ⟨rfl,rfl,scope,runtime,change⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,scope,runtime,h.inward change⟩
  rw [← h.bundle,List.map_cons,List.map_nil]
  iexact A

theorem invoke (h : Inclusion T S f) (call : S.Operation p key (f a) n e v (f b) cost) :
    T.Operation p key a n e v b cost := by
  intro m γ k vs valid lookup size zero rt ordinary
  have loc : S.loc (f a) = T.loc a := by simp only [Table.loc,h.root]
  rw [← loc] at lookup
  refine Rule.consequence (call γ k vs (Eq.mpr (h.valid m a) valid) lookup size zero rt ordinary)
    (by rw [← h.bundle]; exact .rfl) ?_
  intro exit out events
  iintro ⟨%facts,A⟩
  obtain ⟨rfl,rfl,scope,runtime,change⟩ := facts
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,scope,runtime,h.inward change⟩
  rw [← h.bundle,List.map_cons,List.map_nil]
  iexact A

theorem drop (h : Inclusion T S f) (finish : S.Destructor p) : T.Destructor p := by
  intro m γ k vs a valid room
  have done := finish (m := m) (γ := γ) (k := k) (vs := vs) (f a)
    (Eq.mpr (h.valid m a) valid) (by rwa [h.cost])
  simp only [Table.entry,Table.loc,h.dtor,h.root,h.resource] at done
  refine Rule.consequence done .rfl ?_
  intro e out ev
  iintro %facts
  obtain ⟨rfl,step⟩ := facts
  ipureintro
  refine ⟨rfl,step.scopes,?_,step.zero,step.runtime,?_,?_,step.retired⟩
  · exact (h.cost a) ▸ step.size
  · rw [← h.owned]; exact step.keep
  · rw [← h.owned]; exact step.expired

end Theseus.Framework.Automatic.Table.Inclusion

namespace Theseus.Framework.Automatic.Class

variable {σ α : Type} {D : Shape σ}

/-- Embed the public object in an existing implementation table. Equality
of the binding metadata is the only extra obligation. -/
structure Embeds (D : Shape σ) (S : Table α) (f : Object σ → α) : Prop where
  id : ∀ a, S.id (f a) = a.id
  root : ∀ a, S.root (f a) = a.root
  owned : ∀ a, S.owned (f a) = D.owned a
  dtor : ∀ a, S.dtor (f a) = some D.dtor
  cost : ∀ a, S.cost (f a) = D.cleanup a.model

variable {S : Table α} {f : Object σ → α}

def Embeds.view (h : Embeds D S f) : Realization D where
  resource γ a := S.resource γ (f a)
  valid m a := S.valid m (f a)
  active := by
    intro m a live
    rw [← h.root]
    exact S.active live
  present := by
    intro m a j live own
    rw [← h.owned] at own
    exact S.present live own
  keep := by
    intro m out a live same zero rt
    rw [← h.owned] at same
    exact S.keep live same zero rt

theorem Embeds.inclusion (h : Embeds D S f) : Table.Inclusion (table h.view) S f :=
  ⟨h.id,h.root,h.owned,h.dtor,fun _ _ => rfl,fun _ _ => rfl,h.cost⟩

end Theseus.Framework.Automatic.Class
