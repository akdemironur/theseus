import Theseus.Framework.Wrapped
import Theseus.Library.Queue.Implementation
import Theseus.Library.Queue.Links
import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB

/-! Split the actual queue borrow, retaining all unused cells. The array
owner remains in the caller frame across initialization and cleanup. -/
noncomputable section
namespace Theseus.Tests.WrappedQueue
open Framework.Wrapped Logic Logic.Indexed Library Library.Circular Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {a : Addr} {g n : Nat} {s : Queue.Site}
  {m out : Memory} {b : Block} {q : Buffer Int} {xs : List Int} {p : Program}

theorem checked (link : Header.Linked Queue.library p) : Queue.CertifiedSpec p view := by
  rw [view_eq]
  exact Queue.certified link

theorem mutatorObserver (link : Header.Linked Queue.library p) :
    Queue.PushWith Certified p view ∧ Queue.SizeWith Certified p view :=
  ⟨(checked link).push,(checked link).size⟩

theorem callerA : VerifiedMain Queue.clientA (· = 0) (fun _ => False) :=
  Queue.ClientA.caller rfl (checked Queue.linkA).sequential

theorem callerB : VerifiedMain Queue.clientB (· = 20) (fun _ => False) :=
  Queue.ClientB.caller rfl (checked Queue.linkB).sequential

/-- The field update follows the element write in the imported push.
The destination was the first spare, and every remaining spare survives. -/
theorem push (rep : Represents q n xs) (room : xs.length < n) (ready : Queue.Ready m s q)
    {old : Int} (atIndex : q.cells[slot q.capacity q.head q.count]? = some old)
    (dst : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num old))
    (x : Int) :
    heap γ m ∗ Queue.fields γ s q ∗ walk γ s.base g n q.head xs ∗
      walk γ s.base g n (slot n q.head xs.length) (spare q) ⊢ |==>
      (heap γ (Queue.pushAfter m s q b x) ∗ Queue.fields γ s (q.append x) ∗
        walk γ s.base g n q.head (xs ++ [x]) ∗
        walk γ s.base g n (slot n q.head (xs.length+1)) (spare q).tail) := by
  have step := Queue.push_update (γ := γ) ready atIndex dst x
  rw [(expose rep).to_eq,(expose (rep.append room x)).to_eq,spare_append rep room x,
    List.length_append,List.length_singleton] at step
  exact step

theorem borrowEmpty {cells : List Int} (len : cells.length = n) (pos : 0 < n)
    (kind : Storage) (size : Nat) :
    owner γ a.block kind .int size ∗ slice γ a g cells ⊣⊢
      owner γ a.block kind .int size ∗ walk γ a g n 0 [] ∗ walk γ a g n 0 cells := by
  simpa [Buffer.borrow,spare,rotated,slot] using
    withOwner (γ := γ) (a := a) (g := g) (Represents.borrow len pos) kind size

theorem returnStorage (live : Queue.Live s n m) (closed : Queue.Destroyed s m out)
    (kind : Storage) (size : Nat) :
    heap γ m ∗ representation s g n γ xs ∗ owner γ s.base.block kind .int size ⊢ |==>
      (heap γ out ∗ owner γ s.base.block kind .int size ∗
        ∃ cells : List Int, ⌜cells.length = n ∧ Range out s.base n⌝ ∗ slice γ s.base g cells) := by
  rw [representation_eq]
  iintro ⟨W,Q,O⟩
  imod Queue.return_borrow live closed $$ [$W $Q] with ⟨W,H⟩
  imodintro
  iframe

def sample : Buffer Int := ⟨[20,90,91,10],4,3,2⟩

theorem placed : Represents sample 4 [10,20] := by
  refine ⟨rfl,rfl,by decide,rfl,by decide,?_⟩
  intro i hi
  change i < 2 at hi
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem wrapped :
    slice γ a g sample.cells ⊣⊢
      walk γ a g 4 3 [10,20] ∗ walk γ a g 4 1 [90,91] := expose placed

theorem boundary :
    walk γ a g 4 3 [10,20] ⊣⊢ walk γ a g 4 3 [10] ∗ walk γ a g 4 0 [20] :=
  Framework.Wrapped.split (xs := [10]) (ys := [20]) (by decide) (by decide)

theorem replaceAtBase (h : Slot m a b g .int .live (.num 20)) (y : Int) :
    heap γ m ∗ walk γ a g 4 3 [10,20] ⊢ |==>
      (heap γ (put m a b (.num y)) ∗ walk γ a g 4 3 [10,y]) :=
  update (head := 3) (n := 4) (xs := [10,20]) (a := a) (i := 1) (by decide) (by decide) rfl h y

def filled := (sample.append 30).append 40

theorem capacity :
    Represents filled 4 [10,20,30,40] ∧ spare filled = [] ∧
    filled.step (.push 50) = (.pushed false,filled) ∧ filled.step .size = (.size 4,filled) ∧
    (slice γ a g filled.cells ⊣⊢ walk γ a g 4 3 [10,20,30,40]) := by
  have h := (placed.append (by decide) 30).append (by decide) 40
  exact ⟨h,rfl,h.full rfl 50,h.size,full h rfl⟩

theorem emptyFailure (xs : List Int) (positive : 0 < xs.length) (old : Int) :
    (Buffer.borrow xs xs.length).step (.pop old) =
      (.popped false old,Buffer.borrow xs xs.length) :=
  (Represents.borrow rfl positive).empty old

theorem wrongOrder : ¬ Represents sample 4 [20,10] :=
  fun h => (by decide : sample.cells[sample.head]? ≠ some 20) h.front

theorem duplicateOwner (kind : Storage) :
    owner γ a.block kind .int n ∗ owner γ a.block kind .int n ⊢ False := owner_exclusive

theorem zeroCapacity : ¬ Represents q 0 xs := fun h => Nat.lt_irrefl 0 h.positive

theorem missingAllocation (gone : m.blocks[a.block]? = some none) :
    heap γ m ∗ owner γ a.block .auto .int 4 ∗ walk γ a g 4 0 [] ⊢ False := by
  iintro ⟨W,O,-⟩
  ihave %live := owner_agreement $$ [$W $O]
  obtain ⟨_,h⟩ := live
  cases gone.symm.trans h.present

theorem aliasAtBase {g' : Nat} :
    walk γ a g 4 3 [10,20] ∗ walk γ a g' 4 0 [90] ⊢ False :=
  overlap (i := 1) (j := 0) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) rfl

theorem stale (present : m.blocks[a.block]? = some (some b)) (bad : b.generation ≠ g) :
    heap γ m ∗ walk γ a g 4 3 [10,20] ⊢ False := by
  iintro ⟨W,A⟩
  ihave ⟨X,-⟩ := focus (i := 1) (x := 20) (by decide) (by decide) rfl $$ A
  unfold integer
  iapply wrong_generation (a := advance a (slot 4 3 1)) present bad $$ [$W $X]

theorem wrongPhase (present : m.blocks[a.block]? = some (some b))
    (bad : Memory.cellPhase b a.index ≠ .live) :
    heap γ m ∗ walk γ a g 4 3 [10,20] ⊢ False := by
  iintro ⟨W,A⟩
  ihave ⟨X,-⟩ := focus (i := 1) (x := 20) (by decide) (by decide) rfl $$ A
  unfold integer
  ihave %live := Indexed.agreement $$ [$W $X]
  obtain ⟨_,h⟩ := live
  cases Option.some.inj (Option.some.inj (h.present.symm.trans present))
  exact (bad h.state).elim

#print axioms checked
#print axioms mutatorObserver
#print axioms callerA
#print axioms callerB
#print axioms push
#print axioms borrowEmpty
#print axioms returnStorage
#print axioms placed
#print axioms wrapped
#print axioms boundary
#print axioms replaceAtBase
#print axioms capacity
#print axioms emptyFailure
#print axioms wrongOrder
#print axioms duplicateOwner
#print axioms zeroCapacity
#print axioms missingAllocation
#print axioms aliasAtBase
#print axioms stale
#print axioms wrongPhase
end Theseus.Tests.WrappedQueue
