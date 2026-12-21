import RefineQueue
import Theseus.Framework.SpatialPlan
import Theseus.Library.Queue.ChecksA
import Theseus.Library.Queue.ChecksB
import Theseus.Library.Queue.ClientStart

/-! Vary the extraction of writable tickets and the functional adapter
    independently. The provider derives the two pop paths from the selected
    method and its local update. The open callers receive five public rules. -/
noncomputable section
namespace Theseus.Tests.MatchQueue
open Framework Library Library.Queue Library.Circular Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Queue.View} {γ : GName} {s : Site}
  {m : Memory} {g h n : Nat} {xs : List Int} {old : Int} {a : Addr}
  {i : Info} {k : Code} {order : List Nat} {vs stack : Stack} {q : Buffer Int}

/-- The output is outside the receiver. Its ticket travels to the field
    update. The source slot and the allocation tickets must also survive. -/
def Extract : Prop :=
  ∀ (γ : GName) s g (q : Buffer Int) a h old,
    Take iprop((fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s) ∗ output a h old γ)
      iprop(fields γ s q ∗ output a h old γ) iprop(slice γ s.base g q.cells ∗ storage γ s)

theorem byHand : Extract := by
  intro γ s g q a h old
  unfold Take
  iintro ⟨⟨F,B,S⟩,X⟩
  iframe

set_option theseus.traceSpatial true in
theorem planned : Extract := by
  intro γ s g q a h old
  cpp_reserve

/-- Every admissible argument order uses the same footprint. The empty
    branch returns the original reference. Success reads the front element,
    updates the fields and reference, and returns the unchanged array. -/
theorem paths (link : Header.Linked library p) (live : Live s n m) (rep : Represents q n xs)
    (outside : s.outside a) (hd : gather order stack = ([.ptr s.loc,.loc a],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2^31) :
    Certified γ p (.live (.invoke i popName order :: k) stack m) m
      iprop((fields γ s q ∗ output a h old γ) ∗ slice γ s.base g q.cells ∗ storage γ s)
      k vs ((concrete.obj s g n).result γ m xs.tail (boolean (!xs.isEmpty)) 1 (popWrites s a xs)
        (output a h (popped xs old))) := by
  apply Certified.inspect (φ := Ready m s q)
  · iintro ⟨W,⟨F,-⟩,-⟩
    iapply fields.ready live.layout $$ [$W $F]
  intro ready
  apply Certified.inspect (φ := ∃ c, Slot m a c h .int .live (.num old))
  · unfold output integer
    iintro ⟨W,⟨-,X⟩,-⟩
    iapply Indexed.agreement $$ [$W $X]
  rintro ⟨c,target⟩
  cases xs with
  | nil =>
    have keep := Changes.holes m 1 (fun _ => False)
    refine Certified.lift (e := .value (.num 0)) (out := retired m 1)
      (pop_empty link ready rep target hd phase space) ?_
    dsimp only [Indexed.View.result,Queue.View.obj,concrete,representation,popped,List.headD]
    iintro ⟨W,⟨F,X⟩,B,S⟩
    imodintro
    isplitl [W]
    · iapply heap_retired live.range.runtime 1 $$ W
    isplitr
    · ipureintro
      exact ⟨rfl,rfl,live.frame keep (by simp),Changes.holes _ _ _⟩
    isplitr [X]
    · iexists q
      iframe
      ipureintro
      exact rep
    · iexact X
  | cons x tail =>
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    apply Certified.inspect (φ := Slot m (s.cell q.head) b g .int .live (.num x))
    · iintro ⟨W,-,B,-⟩
      ihave %source := slice.atBlock rep.front hb $$ [$W $B]
      ipureintro
      exact source
    intro source
    have step := pop_changes ready target outside x tail
    have valid : Live s n (popAfter m s q a c x) :=
      ⟨(ready.popped outside c x).layout,step.range live.range,live.limit⟩
    refine Certified.lift (e := .value (.num 1)) (out := popAfter m s q a c x)
      (pop_success link ready rep live.limit source scalar target outside hd phase space) ?_
    dsimp only [Indexed.View.result,Queue.View.obj,concrete,representation,popped,List.headD]
    iintro ⟨W,T,B,S⟩
    imod pop_update ready target outside x $$ [$W $T] with ⟨W,F,X⟩
    imodintro
    iframe W X
    isplitr
    · ipureintro
      exact ⟨rfl,rfl,valid,step⟩
    iexists q.advance
    rw [show q.advance.cells = q.cells by rfl]
    iframe
    ipureintro
    exact rep.advance

def Body (p : Program) (V : Queue.View) : Prop := Extract → PopWith Certified p V

theorem provider (link : Header.Linked library p) : Body p Wrapped.view := by
  rw [Wrapped.view_eq]
  intro extract s g n xs a h old outside γ i k vs m order stack hd phase live space
  intro A finish
  dsimp only [Queue.View.obj,concrete,representation]
  iintro ⟨W,⟨%q,%rep,R⟩,X⟩
  have pick := extract γ s g q a h old
  unfold Take at pick
  ihave ⟨T,B⟩ := pick $$ [$R $X]
  iapply paths (g := g) (h := h) (old := old) (i := i)
    link live rep outside hd phase space A finish $$ [$W $T $B]

/-- The direct projection preserves both updates and every possible path. -/
theorem sequential (raw : PopWith Certified p V) : Pop p V := by
  intro s g n xs a h old outside γ i k vs m order stack hd phase live space
  exact (raw s g n xs a h old outside γ i k vs m order stack hd phase live space).rule

theorem direct (body : Body p V) : Pop p V := sequential (body byHand)
theorem matcher (body : Body p V) : Pop p V := sequential (body planned)
theorem adapter (body : Body p V) : Pop p V := RefineQueue.popRule (sequential (body byHand))
theorem both (body : Body p V) : Pop p V := RefineQueue.popRule (sequential (body planned))

/-- The public interface deliberately leaves just the pop operation open. -/
structure Other (p : Program) (V : Queue.View) : Prop where
  construct : Construct p V
  push : Push p V
  size : Queue.Size p V
  destroy : Destroy p V

theorem other (link : Header.Linked library p) : Other p Wrapped.view := by
  rw [Wrapped.view_eq]
  exact ⟨construct_spec link,push_spec link,size_spec link,destroy_spec p⟩

theorem install (rest : Other p V) (method : Pop p V) : Spec p V :=
  ⟨rest.construct,rest.push,method,rest.size,rest.destroy⟩

abbrev GoalA := VerifiedMain clientA (· = 0) (fun _ => False)
abbrev GoalB := VerifiedMain clientB (· = 20) (fun _ => False)

theorem callA (rest : Other clientA V) (method : Pop clientA V) : GoalA :=
  Client.verify (install rest method)
    (show Client.Entry clientA ClientA.source 3 123 ClientA.checks (.size 18) from rfl)
    ⟨by decide,by decide,by decide⟩ (by decide) (by decide)
    (by unfold Fits; decide) (by decide) (by decide)

theorem callB (rest : Other clientB V) (method : Pop clientB V) : GoalB :=
  Client.verify (install rest method)
    (show Client.Entry clientB ClientB.source 2 0 ClientB.checks (.out 12) from rfl)
    ⟨by decide,by decide,by decide⟩ (by decide) (by decide)
    (by unfold Fits; decide) (by decide) (by decide)

theorem directA : GoalA := callA (other linkA) (direct (provider linkA))
theorem directB : GoalB := callB (other linkB) (direct (provider linkB))
theorem matcherA : GoalA := callA (other linkA) (matcher (provider linkA))
theorem matcherB : GoalB := callB (other linkB) (matcher (provider linkB))
theorem adapterA : GoalA := callA (other linkA) (adapter (provider linkA))
theorem adapterB : GoalB := callB (other linkB) (adapter (provider linkB))
theorem bothA : GoalA := callA (other linkA) (both (provider linkA))
theorem bothB : GoalB := callB (other linkB) (both (provider linkB))

theorem wrongAdapter :
    ¬RefineQueue.pops ([10,20],123) ([20],123) ∧ ¬RefineQueue.pops ([],123) ([],0) := by
  fail_if_success
    have : Destroy clientA Wrapped.view → Pop clientA Wrapped.view :=
      fun wrong => RefineQueue.popRule wrong
  fail_if_success
    have : Pop clientB Wrapped.view → Pop clientB Wrapped.view :=
      fun method => RefineQueue.cleanupRule method
  simp [RefineQueue.pops,popped]

theorem missingPermission (γ : GName) (s : Site) (q : Buffer Int) (g : Nat)
    (a : Addr) (h : Nat) (old : Int) :
    Take iprop((fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s) ∗ output a h old γ)
      iprop(fields γ s q ∗ output a h old γ) iprop(slice γ s.base g q.cells ∗ storage γ s) ∧
    ¬iprop(emp ⊢ output a h old γ) := by
  refine ⟨planned γ s g q a h old,?_⟩
  fail_if_success
    have : Take iprop(fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s)
        iprop(fields γ s q ∗ output a h old γ) iprop(slice γ s.base g q.cells ∗ storage γ s) := by
      cpp_reserve
  intro fake
  apply pure_soundness (PROP := Assertion)
  have no : output a h old γ ∗ output a h old γ ⊢ False := Indexed.exclusive
  exact (sep_emp.mpr.trans (sep_mono fake fake)).trans no

#print axioms byHand
#print axioms planned
#print axioms paths
#print axioms provider
#print axioms sequential
#print axioms direct
#print axioms matcher
#print axioms adapter
#print axioms both
#print axioms other
#print axioms install
#print axioms callA
#print axioms callB
#print axioms directA
#print axioms directB
#print axioms matcherA
#print axioms matcherB
#print axioms adapterA
#print axioms adapterB
#print axioms bothA
#print axioms bothB
#print axioms wrongAdapter
#print axioms missingPermission
end Theseus.Tests.MatchQueue
