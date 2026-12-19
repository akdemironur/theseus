import ArrayAccess

noncomputable section
namespace Transfer.Array
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {a b : Item} {xs : Raw} {x : Int}

/-- Each update preserves the lexical scope and every other allocation. The method
parameters leave holes accounted for separately by Change.paid. -/
structure Change (m out : Memory) (a b : Item) : Prop where
  root : b.root = a.root
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  idle : ∀ j, j ∉ shape.owned a → out.blocks[j]? = m.blocks[j]?
  ready : Ready out b

theorem same (h : Ready m a) : Change m m a a :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl,h⟩

theorem change (ok : Ready m a) (h : Image m a xs)
    (accepted : 0 ≤ x ∧ x ≤ 1073741823) (n : Nat) :
    Change m (changed m a xs x) a {a with model := feed.update n a.model x} := by
  change Change _ _ _ {a with model := if 0 < a.model.1 then (0,a.model.1 + x) else (x,a.model.2)}
  by_cases waiting : 0 < a.model.1
  · simp only [changed,waiting,↓reduceIte]
    have preserved : ∀ j, j ∉ shape.owned a →
        (commitPair m a xs (a.model.1 + x)).blocks[j]? = m.blocks[j]? := by
      intro j diff
      have ne : a.root+1 ≠ j := fun eq => diff (owned.mpr (.inr eq.symm))
      simp [commitPair,storePending,storeTotal,put,site,OneField.Site.field,ne]
    refine ⟨rfl,rfl,by simp [commitPair,storePending,storeTotal,put],preserved,?_,
      ⟨initialDomain.1,pairBound ok.ok accepted⟩,_,h.committed (a.model.1 + x)⟩
    exact (preserved 0 (by simp [owned,Ne.symm h.nz])).trans ok.zero
  · simp only [changed,waiting,↓reduceIte]
    have preserved : ∀ j, j ∉ shape.owned a → (storePending m a xs x).blocks[j]? = m.blocks[j]? := by
      intro j diff
      have ne : a.root+1 ≠ j := fun eq => diff (owned.mpr (.inr eq.symm))
      simp [storePending,put,site,OneField.Site.field,ne]
    refine ⟨rfl,rfl,by simp [storePending,put],preserved,?_,
      ⟨accepted,ok.ok.2⟩,_,h.pendingWritten x⟩
    exact (preserved 0 (by simp [owned,Ne.symm h.nz])).trans ok.zero

theorem padded_old {bs : Object.StorageMap} {j n : Nat} {c : Block}
    (h : (Object.holes bs n)[j]? = some (some c)) : j < bs.size := by
  induction n with
  | zero => exact (_root_.Array.getElem?_eq_some_iff.mp h).choose
  | succ n ih =>
    rw [Object.holes,_root_.Array.getElem?_push] at h
    split at h
    · cases h
    exact ih h

theorem Change.paid (h : Change m out a b) (n : Nat) :
    Patch book.book [a] [b] m (Method.padded out n) n := by
  have pad : Ready (Method.padded out n) b := by
    refine view.keep h.ready ?_ ?_ ?_
    · intro j mem
      obtain ⟨_,present⟩ := view.present h.ready mem
      exact Object.holes_at (_root_.Array.getElem?_eq_some_iff.mp present).choose n
    · exact (Object.holes_at (_root_.Array.getElem?_eq_some_iff.mp h.ready.zero).choose n).trans h.ready.zero
    · obtain ⟨_,img⟩ := h.ready.image
      exact img.runtime
  refine ⟨?_,(Object.holes_size out.blocks n).trans (by rw [h.size]),?_,?_,?_⟩
  · intro c mem
    obtain rfl := List.mem_singleton.mp mem
    exact pad
  · exact fun j lt free => (Object.holes_at (show j < out.blocks.size by rwa [h.size]) n).trans
      (h.idle j (fun hj => free ⟨a,.head _,hj⟩))
  · rintro j ⟨c,mem,hj⟩
    obtain rfl := List.mem_singleton.mp mem
    left
    exact ⟨b,.head _,owned.mpr (by rw [h.root]; exact owned.mp hj)⟩
  · intro j c lo live
    have lt := padded_old (bs := out.blocks) (n := n) live
    rw [h.size] at lt
    omega

theorem Change.exchange (h : Change m out a b) (before : Image m a xs) (γ : GName) (n : Nat) :
    heap γ m ∗ tickets γ (items a) ⊢ |==>
      (heap γ (Method.padded out n) ∗ tickets γ (items b)) := by
  obtain ⟨_,after⟩ := h.ready.image
  have refresh := heap.exchange (γ := γ) before.covers (unique b) after.valid
    (fun _ mem => .inl (owned.mpr (by rw [← h.root]; exact owned.mp (source mem))))
    (fun j _ => h.idle j) after.runtime
  iintro H
  imod refresh $$ H with ⟨W,T⟩
  imodintro
  iframe T
  iapply heap_retired after.runtime n $$ W

theorem invocation {p : Program} {f : String} {args : Stack} {γ : GName} {k : Code} {vs : Stack}
    {v : Value} {n : Nat}
    (step : FieldEffect p f (site a).loc args m out v n)
    (before : Image m a xs) (h : Change m out a b)
    (ordinary : Object.Ordinary k) (space : m.blocks.size + n ≤ 2^31) :
    Invocation γ p f (.ptr (site a).loc :: args) m (book.bundle γ [a]) k vs
      (fun actual dest events => iprop(⌜actual = .value v ∧ events = [] ∧
        dest.scopes = m.scopes ∧ dest.constantFloor = none ∧ Patch book.book [a] [b] m dest n⌝ ∗
        book.bundle γ [b])) := by
  refine OrdinaryEffect.changed (FieldEffect.ordinary step) ordinary space (h.exchange before γ n)
    (F := iprop(emp)) .rfl ?_
  obtain ⟨_,after⟩ := h.ready.image
  iintro ⟨B,-⟩
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,h.scopes,after.runtime,h.paid n⟩
  simp only [book,Table.bundle,Class.table,view]
  iframe

theorem observe {p : Program} (link : Header.Linked library p) : Class.Query p view total := by
  constructor
  intro i l id pos arg a n _ room m γ k vs valid lookup size _ _ ordinary
  have ok : Ready m a := valid
  obtain ⟨xs,img⟩ := ok.image
  refine (invocation (observation link img) img (same ok) ordinary (by rwa [size])).nullary ?_
  exact Object.addressOf (Eval.cast (Eval.var lookup) (by decide) rfl) img.direct.address

theorem invoke {p : Program} (link : Header.Linked library p) : Class.IntCall p view feed := by
  constructor
  intro i l id pos arg a n x fit allowed room m γ k vs valid lookup size _ _ ordinary
  have ok : Ready m a := valid
  obtain ⟨xs,img⟩ := ok.image
  change decide (0 ≤ x ∧ x ≤ 1073741823) = true at allowed
  have accepted : 0 ≤ x ∧ x ≤ 1073741823 := of_decide_eq_true allowed
  have sum := sumFits (pairBound ok.ok accepted)
  refine (invocation (mutation link img x sum) img (change ok img accepted n)
    ordinary (by rwa [size])).unary
    (Object.addressOf (Eval.var lookup) img.direct.address) ?_
  have lit : literal ⟨.int,.prvalue,arg⟩ x = .num x := by
    change convert .int x = _
    have z := arithmetic_int fit
    simp [arithmetic] at z
    split at z <;> simp_all
  rw [← lit]
  exact Eval.lit

end Transfer.Array
