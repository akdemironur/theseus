import Theseus.Library.EmptyScope
import Theseus.Library.IntList.ClientStart

/-! At the early return, output destruction runs first. The second list
then exits before the first list. No block survives the enclosing scope. -/
noncomputable section
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def expiry : Code := .expire :: ending
def unwind (s : Site) (k : Code) : Code := .destroy dtorName (.loc s.loc) :: k
def cleanup (r : Places) (f : File) : Code :=
  .destroy "" (.loc r.out) :: unwind (r.b f) (unwind (r.a f) expiry)

variable {p : Program} {V : View} {m out : Memory} {f : File} {r : Places}
  {xs ys : List Node} {answer : Int} {b : Block} {i j : Nat} {s t : Site}

theorem root (s : Site) (xs : List Node) : footprint s xs s.root :=
  .inl ⟨Nat.le_refl _,Nat.le_add_right _ _⟩

theorem Context.actions (c : Context V m f r xs ys)
    (present : m.blocks[r.result]? = some (some b)) :
    m.actions = [("",.loc r.out),(dtorName,.loc (r.b f).loc),(dtorName,.loc (r.a f).loc)] := by
  obtain ⟨one,left,phase₁⟩ := V.active c.pair.left
  obtain ⟨two,right,phase₂⟩ := V.active c.pair.right
  have ne : r.right ≠ r.result := by
    intro eq
    exact c.pair.other (eq ▸ root (r.b f) ys)
  have different : (Value.loc (r.b f).loc == Value.loc r.out) = false := by
    change (r.right == r.result && true) = false
    simp [ne]
  have same : ∀ d : Addr, (Value.loc d == Value.loc d) = true := by
    intro d
    change (d.block == d.block && d.index == d.index) = true
    simp
  have phase := (c.pair.simple present).2.2.1
  simp only [Places.a,Places.b,Site.loc,Places.out] at different left right ⊢
  simp [Memory.actions,c.scopes,Places.scope,Places.a,Places.b,Site.loc,Places.out,
    left,right,phase₁,phase₂,present,phase,
    show (Phase.live != Phase.ended) = true by rfl,Memory.interleaveExits,different,same]

theorem Context.exit (c : Context V m f r xs ys)
    (present : m.blocks[r.result]? = some (some b)) (nz : r.result ≠ 0) :
    To p (.live (.leave :: ending) [.num answer] m)
      (.live (unwind (r.b f) (unwind (r.a f) expiry)) [.num answer] (Dynamic.released m r.result)) := by
  refine To.step (u := .live (cleanup r f) [.num answer] m) ?_ rfl ?_
  · change [State.live (cleanupCode m ++ ending) [.num answer] m] = _
    rw [cleanupCode,c.actions present]
    rfl
  exact ScalarExit.destroy (c.pair.simple present) nz present

theorem released_frame (live : V.live m s xs) (outside : ¬footprint s xs j) (nz : j ≠ 0) :
    V.live (Dynamic.released m j) s xs :=
  V.frame live (fun _ own => Dynamic.released_other _ (by rintro rfl; exact outside own))
    ((Dynamic.released_other _ (Ne.symm nz)).trans (V.guard live)) (by change m.constantFloor = none; exact V.runtime live)

theorem released_cover (h : Pair V m j s t xs ys) (present : m.blocks[j]? = some (some b))
    {i : Nat} {c : Block} (live : (Dynamic.released m j).blocks[i]? = some (some c)) :
    footprint s xs i ∨ footprint t ys i := by
  have ne : i ≠ j := by
    rintro rfl
    rw [Dynamic.released_at present] at live
    cases live
  rw [Dynamic.released_other m ne] at live
  exact (h.cover i c live).imp_right (fun right => right.resolve_right (fun eq => ne eq.1))

theorem survivor (step : Destroyed t ys m out) (live : out.blocks[i]? = some (some b)) :
    m.blocks[i]? = some (some b) ∧ ¬footprint t ys i := by
  have away : ¬footprint t ys i := by intro mem; rw [step.expired _ mem] at live; cases live
  have prior : i < m.blocks.size := by
    apply Nat.lt_of_not_ge
    intro ge
    rw [step.retired _ ge (Array.getElem?_eq_some_iff.mp live).choose] at live
    cases live
  exact ⟨(step.other i prior away).symm.trans live,away⟩

theorem exit_frame (live : V.live m s xs) (step : Destroyed t ys m out)
    (apart : ∀ j, footprint s xs j → ¬footprint t ys j) (guard : out.blocks[0]? = some none) :
    V.live out s xs :=
  V.frame live (fun _ mem => step.other _ (V.bound live mem) (apart _ mem)) guard step.runtime

theorem leave_inactive {sc : Scope} (scope : m.scopes = [sc,{}]) (clean : reclaimed m) :
    m.leave = {m with scopes := [{}]} :=
  EmptyScope.leave scope clean

/-! Discharge the scalar permissions at physical retirement, invoke the
two public destructor contracts and reach the empty return store. -/
variable {p : Program} {V : View} {m out : Memory} {γ : GName} {f : File}
  {r : Places} {s t : Site} {answer : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Node} {hist : Word} {F : Assertion} {sc : Scope}

private theorem sweep (last : Finish p γ answer post) (clean : reclaimed m) (scope : m.scopes = [sc,{}]) :
    heap γ m ⊢ wp p (.live expiry [.num answer] m) hist post := by
  have expire : To p (.live expiry [.num answer] m)
      (.live ending [.num answer] m.leave) := Segment.one rfl rfl
  apply expire.wp
  rw [leave_inactive scope clean]
  have keep : heap γ m ⊢ heap γ {m with scopes := [{}]} :=
    heap.transport (fun _ _ live => live) rfl
  exact keep.trans (last _ _ rfl clean)

theorem exit_one (spec : Spec p V) (live : V.live m s xs)
    (room : m.blocks.size + 2 + xs.length ≤ 2^31)
    (next : ∀ out, Destroyed s xs m out → out.blocks[0]? = some none →
      iprop(heap γ out ∗ F ⊢ wp p (.live k [.num answer] out)
        (hist ++ [.entered ⟨s.loc,0,dtorName⟩]) post)) :
    heap γ m ∗ V.own γ s xs ∗ F ⊢ wp p (.live (unwind s k) [.num answer] m) hist post := by
  refine spec.destroy γ m s xs k [.num answer] live room hist post F ?_
  intro result out events
  iintro ⟨W,%facts,H⟩
  obtain ⟨rfl,rfl,gone,guard⟩ := facts
  simp only [resume]
  iapply next out gone guard $$ [$W $H]

private theorem exit_pair (last : Finish p γ answer post) (spec : Spec p V)
    (left : V.live m s xs) (right : V.live m t ys) (scope : m.scopes = [sc,{}])
    (apart : ∀ j, footprint s xs j → ¬footprint t ys j)
    (cover : ∀ (i : Nat) b, m.blocks[i]? = some (some b) → footprint s xs i ∨ footprint t ys i)
    (room : m.blocks.size + 2 + ys.length + 2 + xs.length ≤ 2^31) :
    heap γ m ∗ V.own γ t ys ∗ V.own γ s xs ⊢
      wp p (.live (unwind t (unwind s expiry)) [.num answer] m) [] post := by
  refine exit_one spec right (by omega) ?_
  intro mid first guard
  have active := exit_frame left first apart guard
  refine BIBase.Entails.trans ?_ (exit_one (γ := γ) (F := iprop(emp)) spec active
    (by rw [first.size]; exact room) ?_)
  · iintro ⟨W,H⟩; iframe
  intro out second _
  have clean : reclaimed out := by
    intro i b live
    obtain ⟨earlier,notLeft⟩ := survivor second live
    obtain ⟨original,notRight⟩ := survivor first earlier
    exact (cover i b original).elim notLeft notRight
  iintro ⟨W,-⟩
  iapply sweep last clean (second.scopes.trans (first.scopes.trans scope)) $$ W

theorem leave (last : Finish p γ answer post) (spec : Spec p V)
    (c : Context V m f r xs ys) (room : m.blocks.size + 2 + ys.length + 2 + xs.length ≤ 2^31) :
    heap γ m ∗ V.own γ (r.a f) xs ∗ V.own γ (r.b f) ys ∗ owner γ r.result .auto .int 1 ∗
      integer γ r.out 0 answer ⊢ wp p (.live (.leave :: ending) [.num answer] m) [] post := by
  iintro ⟨W,A,B,O,X⟩
  ihave %owned := owner_agreement $$ [$W $O]
  obtain ⟨b,alloc⟩ := owned
  have left := released_frame c.pair.left c.pair.outside alloc.nz
  have right := released_frame c.pair.right c.pair.other alloc.nz
  have endScope := exit_pair last spec left right c.scopes c.pair.separate
    (fun _ _ live => released_cover c.pair alloc.present live) (by rw [Dynamic.released_size]; exact room)
  have retire := retire_array (γ := γ) (xs := [answer]) (g := 0) alloc
    (Dynamic.released_at alloc.present) (fun _ => Dynamic.released_other m) (V.runtime left)
  have one : integer γ r.out 0 answer ⊢ slice γ r.out 0 [answer] := by
    simp only [slice]
    iintro X; iframe
  have discharged : heap γ m ∗ V.own γ (r.a f) xs ∗ V.own γ (r.b f) ys ∗
      owner γ r.result .auto .int 1 ∗ integer γ r.out 0 answer ⊢
      wp p (.live (unwind (r.b f) (unwind (r.a f) expiry)) [.num answer]
        (Dynamic.released m r.result)) [] post := by
    refine BIBase.Entails.trans ?_ wp_update
    iintro ⟨W,A,B,O,X⟩
    ihave Y := one $$ X
    dsimp only [Places.out]
    imod retire $$ [$W $O $Y] with W
    imodintro
    iapply endScope $$ [$W $B $A]
  iapply (c.exit alloc.present alloc.nz).wp discharged $$ [$W $A $B $O $X]

end Theseus.Library.IntList.Caller
