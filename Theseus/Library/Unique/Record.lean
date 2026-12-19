import Theseus.Library.Unique.Asset
import Theseus.Library.Unique.Layout

/-! One root, its pointer field and an optional, separately owned int.
Each permission names exactly one key. The owner of the int may move
without moving or rewriting the referenced storage. -/
noncomputable section
namespace Theseus.Library.Unique
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def record (s : Site) (q : Point) : Batch :=
  [(ownerKey s.root,.owner .auto ty 1),
   (ownerKey s.member,.owner .member (.ptr .int) 1),
   (cellKey s.field,.cell 0 (.ptr .int) .live (ptr q))]

def handle (γ : GName) (s : Site) (q : Point) := tickets γ (record s q)

def payload : Holding → Batch
  | none => []
  | some (j,x) =>
    [(ownerKey j,.owner (.dynamic false) .int 1),(cellKey ⟨j,0⟩,intEntry 0 x)]

variable {m out : Memory} {s d : Site} {γ : GName} {q r : Point} {h : Holding}
  {k : Key} {e : Entry}

theorem payload.asset : tickets γ (payload h) ⊣⊢ Unique.asset γ h := by
  cases h with
  | none => simp only [payload,tickets,Unique.asset]; constructor <;> iintro H <;> iexact H
  | some x =>
    rcases x with ⟨j,x⟩
    simp only [payload,tickets,Unique.asset,owner,integer,cell,intEntry]
    constructor
    · iintro ⟨O,X,-⟩; iframe
    · iintro ⟨O,X⟩; iframe

theorem payload.covers (ready : Target m (targetOf h)) :
    Covers m (payload h) (fun j => targetOf h = some j) := by
  intro k e ok inside
  rw [inside] at ready
  cases h with
  | none => cases inside
  | some x =>
    rcases x with ⟨j,x⟩
    have eq : j = k.1 := Option.some.inj inside
    subst j
    obtain ⟨b,a,_⟩ := ready
    simpa only [payload,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
      using ok.single rfl a.present a.extent

theorem record.unique (l : Layout m s) : ((record s q).map Prod.fst).Nodup := by
  simp [record,ownerKey,cellKey,Site.field,Nat.ne_of_lt l.before]

theorem record.inside (mem : k ∈ (record s q).map Prod.fst) : s.ownsBlock k.1 := by
  simp only [record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr rfl

theorem record.covers (l : Layout m s) : Covers m (record s q) s.ownsBlock := by
  intro k e ok inside
  simp only [record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases inside with root|member
  · exact .inl (ok.record root l.header rfl)
  · obtain ⟨_,hv⟩ := l.member
    exact .inr (ok.single member hv rfl)

theorem record.valid (ready : Ready m s q) (mem : (k,e) ∈ record s q) : Valid m k e := by
  simp only [record,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := s.header) ⟨ready.layout.nz,ready.layout.header,rfl,rfl,rfl⟩
  · exact .allocation (b := s.image q) ⟨ready.cell.nz,ready.cell.present,rfl,rfl,rfl⟩
  · exact .element ready.cell

theorem handle.exclusive : handle γ s q ∗ handle γ d r ⊢ ⌜s.root ≠ d.root⌝ := by
  by_cases eq : s.root = d.root
  · simp only [handle,record,tickets,eq]
    iintro ⟨⟨O,-⟩,P,-⟩
    ihave %bad := ticket.exclusive $$ [$O $P]
    contradiction
  · iintro _; ipureintro; exact eq

theorem handle.ready (l : Layout m s) (target : Target m q) :
    heap γ m ∗ handle γ s q ⊢ ⌜Ready m s q⌝ := by
  simp only [handle,record,tickets]
  iintro ⟨H,-,-,X,-⟩
  have ok : heap γ m ∗ ticket γ (cellKey s.field) (.cell 0 (.ptr .int) .live (ptr q)) ⊢
      ⌜∃ b, Slot m s.field b 0 (.ptr .int) .live (ptr q)⌝ := agreement
  ihave %slot := ok $$ [$H $X]
  ipureintro
  exact Ready.of_layout l target slot

end Theseus.Library.Unique
