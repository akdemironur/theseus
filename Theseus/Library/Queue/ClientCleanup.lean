import Theseus.Library.ScalarExit
import Theseus.Library.Queue.ClientMethods

/-! The caller's output object can be younger than the queue. In that
case interleaved cleanup retires the output before invoking the queue's
implicit destructor. The later block exit skips all retired objects. -/
noncomputable section
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {d : Layout} {s : Site} {j n : Nat} {m out : Memory} {V : View} {γ : GName}
  {b : Block} {k : Code} {vs : Stack} {xs cells : List Int} {answer old : Int}

def remove (m : Memory) (j : Nat) := Dynamic.released m j

theorem remove.dead (present : m.blocks[j]? = some (some b)) :
    (remove m j).blocks[j]? = some none := Dynamic.released_at present

theorem remove.other (i : Nat) (diff : i ≠ j) :
    (remove m j).blocks[i]? = m.blocks[i]? := Dynamic.released_other m diff

theorem Context.remove_live (h : Context d s j m) (live : V.live s n m) :
    V.live s n (remove m j) := by
  refine V.preserve live ?_ (V.range live).runtime
  intro i hi
  apply remove.other
  rintro rfl
  exact hi.elim h.away h.apart

theorem Context.remove_covers (ctx : Context d s j m) (present : m.blocks[j]? = some (some b)) :
    Covers s j (remove m j) := by
  intro i c hc
  by_cases diff : i = j
  · subst i
    simp [remove.dead present] at hc
  · rw [remove.other _ diff] at hc
    exact ctx.covers _ _ hc

theorem destroyScalar (simple : Simple b) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (remove m j)) :=
  ScalarExit.destroy simple nz present

def leftIds (d : Layout) (s : Site) (j : Nat) :=
  if d.outFirst then [j,s.base.block] else [s.base.block]

def survivors (d : Layout) (s : Site) (j : Nat) (m : Memory) : Memory :=
  ⟨m.blocks,[{owned := leftIds d s j},{}]⟩

structure Pending (d : Layout) (s : Site) (j : Nat) (m : Memory) : Prop where
  start : s.base.index = 0
  scopes : Scoped d s j m
  covers : Covers s j m
  dead : d.outFirst = false → m.blocks[j]? = some none

theorem Pending.cleaned (h : Pending d s j m) (gone : Destroyed s m out) :
    Reverse.Client.Footprint (survivors d s j out) (leftIds d s j) := by
  refine ⟨⟨[],rfl⟩,?_⟩
  intro i c hc
  change out.blocks[i]? = some (some c) at hc
  have outside : ¬s.ownsBlock i := by
    intro inside
    simp [gone.retired _ inside] at hc
  rw [gone.same _ outside] at hc
  obtain ⟨which,plain⟩ := (h.covers i c hc).resolve_left outside
  refine ⟨?_,plain.1⟩
  rcases which with eq|eq
  · subst i
    cases first : d.outFirst <;> simp [leftIds,first]
  · subst i
    cases first : d.outFirst
    · simp [h.dead first] at hc
    · simp [leftIds,first]

theorem Pending.leave (h : Pending d s j m) (gone : Destroyed s m out) :
    out.leave = (survivors d s j out).leave := by
  obtain ⟨names,sc⟩ := h.scopes
  have queueDead := gone.retired s.root ⟨Nat.le_refl _,by omega⟩
  have expired : ∀ (i : Nat), out.blocks[i]? = some none →
      Memory.retire out.blocks.size out.blocks i = out.blocks := by
    intro i dead
    cases out.blocks.size <;> simp [Memory.retire,dead]
  cases first : d.outFirst with
  | true =>
    simp [Memory.leave,gone.scopes,sc,order,first,queueDead,Memory.expire,
      expired _ queueDead,survivors,leftIds]
  | false =>
    have dead : out.blocks[j]? = some none := by
      by_cases inside : s.ownsBlock j
      · exact gone.retired _ inside
      · rw [gone.same _ inside,h.dead first]
    simp [Memory.leave,gone.scopes,sc,order,first,dead,queueDead,Memory.expire,
      expired _ dead,expired _ queueDead,survivors,leftIds]

/-! After returning the borrowed slice, consume whole-allocation and
element ownership at the real expiration step. The intermediate store
is empty before the final machine transition erases it. -/
def kept (γ : GName) (d : Layout) (j : Nat) (old : Int) : Assertion :=
  if d.outFirst then iprop(owner γ j .auto .int 1 ∗ output ⟨j,0⟩ 0 old γ)
  else iprop(emp)

def objects (d : Layout) (s : Site) (j : Nat) (old : Int) (cells : List Int) :
    Reverse.Client.Objects :=
  if d.outFirst then [(j,[old]),(s.base.block,cells)] else [(s.base.block,cells)]

def expiry : Code := [.expire,.jump .ret,.endCall "main" .int]
def post (z : Int) := results (· = z) (fun _ => False)

theorem sweep (h : Pending d s j m) (gone : Destroyed s m out) (size : cells.length = n) :
    heap γ out ∗ slice γ s.base 0 cells ∗ owner γ s.base.block .auto .int n ∗ kept γ d j old ⊢
      wp p (.live expiry [.num answer] out) [] (post answer) := by
  have mapped : (objects d s j old cells).map Prod.fst = leftIds d s j := by
    cases first : d.outFirst <;> simp [objects,leftIds,first]
  have cleared := h.cleaned gone
  have release := Reverse.Client.cleanup (γ := γ) (objects := objects d s j old cells)
    (m := survivors d s j out) (by rw [mapped]; exact cleared)
  have transport : heap γ out ⊢ heap γ (survivors d s j out) :=
    heap.transport (fun _ _ h => h) rfl
  have endScope : To p (.live expiry [.num answer] out)
      (.live [.jump .ret,.endCall "main" .int] [.num answer] out.leave) := Segment.one rfl rfl
  apply endScope.wp
  rw [h.leave gone]
  refine BIBase.Entails.trans ?_ wp_update
  refine BIBase.Entails.trans (Q := iprop(heap γ (survivors d s j out) ∗
    Reverse.Client.issued γ (objects d s j old cells))) ?_ ?_
  · have base : s.base = ⟨s.base.block,0⟩ := by rw [← h.start]
    rw [base,← size]
    cases first : d.outFirst <;>
      simp only [objects,kept,first,↓reduceIte,Bool.false_eq_true,Reverse.Client.issued,output]
    · iintro ⟨W,X,A,-⟩
      ihave W := transport $$ W
      iframe
    · iintro ⟨W,X,A,O,Y⟩
      ihave W := transport $$ W
      simp only [List.length_cons,List.length_nil,slice]
      iframe
  · iintro H
    imod release $$ H with ⟨W,%clean⟩
    imodintro
    have none : (survivors d s j out).leave.actions = [] := by
      simp [Memory.actions,clean.2,Memory.interleaveExits]
    iapply (Arguments.mainReturn none).wp (wp_end ?_) $$ W
    iintro _
    unfold post results
    ipureintro
    rfl

def destroyQueue (s : Site) : Code := .destroy "" (.loc s.loc) :: expiry

theorem destroy (spec : Spec p V) (live : V.live s n m) (h : Pending d s j m) :
    heap γ m ∗ V.own s 0 n γ xs ∗ owner γ s.base.block .auto .int n ∗ kept γ d j old ⊢
      wp p (.live (destroyQueue s) [.num answer] m) [] (post answer) := by
  refine spec.destroy s γ 0 n xs m expiry [.num answer] live [] (post answer)
    iprop(owner γ s.base.block .auto .int n ∗ kept γ d j old) ?_
  intro e out ev
  iintro ⟨W,⟨%cells,%facts,X⟩,A,F⟩
  obtain ⟨rfl,rfl,gone,size,_⟩ := facts
  simp only [resume,List.append_nil]
  iapply sweep h gone size $$ [$W $X $A $F]

def returning : Code := [.jump .ret,.leave,.endCall "main" .int]

def cleanup (d : Layout) (s : Site) (j : Nat) :=
  if d.outFirst then destroyQueue s else .destroy "" (.loc ⟨j,0⟩) :: destroyQueue s

theorem leave {b : Block} (ctx : Context d s j m) (live : V.live s n m)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live returning [.num answer] m) (.live (cleanup d s j) [.num answer] m) := by
  refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num answer] m)
    rfl rfl (Segment.one ?_ rfl)
  change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num answer] m] = _
  rw [cleanupCode, ctx.actions live present]
  cases first : d.outFirst <;> simp [cleanup,first] <;> rfl

theorem finish (spec : Spec p V) (live : V.live s n m) (ctx : Context d s j m) :
    heap γ m ∗ rights γ V s n j xs old ⊢
      wp p (.live returning [.num answer] m) [] (post answer) := by
  unfold rights ownership
  iintro ⟨W,Q,X,O,A⟩
  ihave %owned := owner_agreement $$ [$W $O]
  obtain ⟨b,alloc⟩ := owned
  have exit := leave (answer := answer) (p := p) ctx live alloc.present
  cases first : d.outFirst with
  | true =>
    have pending : Pending d s j m := ⟨ctx.start,ctx.scopes,ctx.covers,by simp [first]⟩
    have last := destroy (γ := γ) (xs := xs) (old := old) (answer := answer) spec live pending
    simp only [cleanup,kept,first,↓reduceIte] at exit last
    iapply exit.wp last
    iframe
  | false =>
    have dead := remove.dead alloc.present
    have pending : Pending d s j (remove m j) :=
      ⟨ctx.start,ctx.scopes,ctx.remove_covers alloc.present,fun _ => dead⟩
    have still := ctx.remove_live live
    have drop := destroyScalar (p := p) (k := destroyQueue s) (vs := [.num answer])
      (ctx.simple alloc.present) alloc.nz alloc.present
    simp only [cleanup,first,Bool.false_eq_true,↓reduceIte] at exit
    have path := exit.trans drop
    have retire := retire_array (γ := γ) (xs := [old]) (g := 0) alloc dead remove.other
      (V.range still).runtime
    have last := destroy (γ := γ) (xs := xs) (old := old) (answer := answer) spec still pending
    simp only [kept, first,Bool.false_eq_true,↓reduceIte] at last
    have discharged : heap γ m ∗ owner γ j .auto .int 1 ∗ output ⟨j,0⟩ 0 old γ ∗
        V.own s 0 n γ xs ∗ owner γ s.base.block .auto .int n ⊢
        wp p (.live (destroyQueue s) [.num answer] (remove m j)) [] (post answer) := by
      refine BIBase.Entails.trans ?_ wp_update
      unfold output
      iintro ⟨W,O,X,Q,A⟩
      have one : integer γ ⟨j,0⟩ 0 old ⊢ slice γ ⟨j,0⟩ 0 [old] := by
        simp only [slice]
        iintro X
        iframe
      ihave Y := one $$ X
      imod retire $$ [$W $O $Y] with W
      imodintro
      iapply last
      iframe
    iapply path.wp discharged
    iframe

end Theseus.Library.Queue.Client
