import RefineUnique
import Theseus.Framework.SpatialPlan
import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.Interleaved

/-! Compare extraction and the functional transfer adapter on distinct
    move assignment. Only the destination's previous allocation can be
    disposed. The incoming allocation stays in the caller's frame. -/
noncomputable section
namespace Theseus.Tests.MatchUnique
open Framework Logic Logic.Indexed Library Library.Unique Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : Unique.View}

def request (V : Unique.View) (γ : GName) (s d : Site) (h r : Holding) : Assertion :=
  iprop(V.hold γ s (targetOf h) ∗ V.hold γ d (targetOf r) ∗ asset γ h)

def returned (V : Unique.View) (γ : GName) (m : Memory) (s d : Site) (h r : Holding) : Ensures :=
  fun e out ev => iprop(⌜e = .value (.loc s.loc) ∧ ev = [] ∧ V.valid out s r ∧
    V.valid out d none ∧ Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (targetOf h)⌝ ∗
    V.hold γ s (targetOf r) ∗ V.hold γ d none)

def Primitive (p : Program) (V : Unique.View) : Prop :=
  ∀ γ m s d h r k vs, Object.Ordinary k → V.valid m s h → V.valid m d r →
    s.root ≠ d.root → Apart h r → m.blocks.size + 5 ≤ 2^31 →
    Invocation γ p assignName [.ptr s.loc,.loc d.loc] m
      (request V γ s d h r) k vs (returned V γ m s d h r)

/-- Assignment needs the source handle, but never opens its pointee. -/
theorem provider (link : Header.Linked library p) : Primitive p concrete := by
  intro γ m s d h r k vs ordinary dst src ne apart room i order stack hd
  have read : heap γ m ∗ request concrete γ s d h r ⊢
      ⌜Ready m s (targetOf h) ∧ Ready m d (targetOf r)⌝ := by
    dsimp only [request,concrete]
    iintro ⟨W,H,G,-⟩
    ihave %first := handle.ready dst.1 dst.2 $$ [$W $H]
    ihave %second := handle.ready src.1 src.2 $$ [$W $G]
    ipureintro
    exact ⟨first,second⟩
  apply Rule.inspect read
  rintro ⟨first,second⟩
  refine Rule.lift (out := assignMem m s d (targetOf h) (targetOf r)) (exit := .value (.loc s.loc))
    (Unique.assign link first second ne apart hd ordinary room) ?_
  obtain ⟨a,b⟩ := assign_ready first second ne apart
  have post := assign_post first second ne
  have change := handle.move (γ := γ) (h := h) (q := targetOf h) (r := targetOf r)
    first.layout second.layout dst.2 a b post ne (fun _ w =>
      w.imp (fun e => .inr e) (fun e => .inr e))
  dsimp only [request,returned,concrete]
  iintro ⟨W,H,G,A⟩
  imod change $$ [$W $H $G $A] with ⟨W,H,G⟩
  imodintro
  iframe W H G
  ipureintro
  exact ⟨rfl,rfl,⟨a.layout,a.target⟩,⟨b.layout,b.target⟩,post⟩

def Gathering (V : Unique.View) : Prop :=
  ∀ γ s d h r, Take iprop(V.own γ s h ∗ V.own γ d r) (request V γ s d h r) (asset γ r)

theorem gatherManual (V : Unique.View) : Gathering V := by
  intro γ s d h r
  unfold Take request Unique.View.own
  iintro ⟨⟨D,A⟩,S,B⟩
  isplitr [B]
  · iframe
  · iexact B

set_option theseus.traceSpatial true in
theorem gatherMatched (V : Unique.View) : Gathering V := by
  intro γ s d h r
  unfold request Unique.View.own
  cpp_ordered

/-- Derive separation from the two owners, run the provider on the
    extracted permissions and attach the framed asset to the destination. -/
theorem assemble (body : Primitive p V) (select : Gathering V) : Assign p V := by
  intro γ m s d h r k vs ordinary dst src room i order stack hd
  have separate : heap γ m ∗ (V.own γ s h ∗ V.own γ d r) ⊢
      ⌜s.root ≠ d.root ∧ Apart h r⌝ := by
    unfold Unique.View.own
    iintro ⟨-,⟨F,X⟩,G,Y⟩
    ihave %different := V.distinct $$ [$F $G]
    ihave %apart := asset.apart $$ [$X $Y]
    ipureintro
    exact ⟨different,apart⟩
  apply Rule.inspect separate
  rintro ⟨different,apart⟩
  have step := body γ m s d h r k vs ordinary dst src different apart room i order stack hd
  refine Take.rule step (select γ s d h r) ?_
  intro e out w
  have zero : asset γ none = iprop(emp) := rfl
  have nil : targetOf none = none := rfl
  simp only [movedTo,Unique.View.own,returned,zero,nil]
  iintro ⟨⟨%facts,H,G⟩,B⟩
  iframe H G B
  ipureintro
  exact facts

theorem direct (body : Primitive p V) : Assign p V := assemble body (gatherManual V)
theorem matcher (body : Primitive p V) : Assign p V := assemble body (gatherMatched V)
theorem adapter (body : Primitive p V) : Assign p V :=
  RefineUnique.transferRule (assemble body (gatherManual V))
theorem both (body : Primitive p V) : Assign p V :=
  RefineUnique.transferRule (assemble body (gatherMatched V))

/-- Exclude assignment from the other linked operations. -/
structure Other (p : Program) (V : Unique.View) : Prop where
  empty : Unique.Empty p V
  adopt : Adopt p V
  move : Move p V
  get : Get p V
  release : Release p V
  reset : Reset p V
  self : SelfAssign p V
  destroy : Destroy p V

theorem other (link : Header.Linked library p) : Other p concrete :=
  ⟨empty_spec link,adopt_spec link,move_spec link,get_spec link,release_spec link,
   reset_spec link,self_spec link,destroy_spec link⟩

theorem install (rest : Other p V) (method : Assign p V) : Spec p V :=
  ⟨rest.empty,rest.adopt,rest.move,rest.get,rest.release,rest.reset,method,rest.self,rest.destroy⟩

open Framework.Automatic

/-- Two transfers followed by self assignment, reset and stack unwinding. -/
theorem openB (spec : Spec programB V) : Complete programB 20 := by
  cpp_client

/-- A third owner lies between the source and destination. -/
theorem openC (spec : Spec interleaved V) : Complete interleaved 47 := by
  cpp_client

theorem callB (rest : Other programB V) (method : Assign programB V) : Complete programB 20 :=
  openB (install rest method)
theorem callC (rest : Other interleaved V) (method : Assign interleaved V) : Complete interleaved 47 :=
  openC (install rest method)

theorem linkC : Header.Linked library interleaved := by
  constructor <;> first | rfl | decide

theorem directB : Complete programB 20 := callB (other linkB) (direct (provider linkB))
theorem directC : Complete interleaved 47 := callC (other linkC) (direct (provider linkC))
theorem matcherB : Complete programB 20 := callB (other linkB) (matcher (provider linkB))
theorem matcherC : Complete interleaved 47 := callC (other linkC) (matcher (provider linkC))
theorem adapterB : Complete programB 20 := callB (other linkB) (adapter (provider linkB))
theorem adapterC : Complete interleaved 47 := callC (other linkC) (adapter (provider linkC))
theorem bothB : Complete programB 20 := callB (other linkB) (both (provider linkB))
theorem bothC : Complete interleaved 47 := callC (other linkC) (both (provider linkC))

/-- A self move cannot stand in for distinct assignment, even at the
    level of the public postcondition on the store. -/
theorem wrongAdapter (V : Unique.View) (m out : Memory) (s d : Site) (h r : Holding)
    (e : Exit) (w : Word) :
    (RefineUnique.self V s).Facts h h m e out w →
    ¬(RefineUnique.transfer V s d).Facts (h,r) (r,none) m e out w := by
  fail_if_success
    have : SelfAssign programB V → Assign programB V := fun wrong => RefineUnique.transferRule wrong
  intro self distinct
  have a : out.blocks.size = m.blocks.size + 1 := self.size
  have b : out.blocks.size = m.blocks.size + 5 := distinct.size
  omega

/-- Removing the incoming asset leaves the two handles intact. The
    matcher must refuse the full frame and no fresh asset comes from emp. -/
theorem missingPermission (V : Unique.View) (γ : GName) (s d : Site) (h : Holding) (j : Nat) (x : Int) :
    (¬iprop(emp ⊢ asset γ (some (j,x)))) ∧
    (Take iprop(V.own γ s h ∗ V.hold γ d (some j))
        (request V γ s d h (some (j,x))) (asset γ (some (j,x))) →
      iprop(V.own γ s h ∗ V.own γ d (some (j,x)) ⊢ False)) := by
  fail_if_success
    have : Take iprop(V.own γ s h ∗ V.hold γ d (some j))
        (request V γ s d h (some (j,x))) (asset γ (some (j,x))) := by
      unfold request Unique.View.own
      cpp_ordered
  constructor
  · intro fake
    apply pure_soundness (PROP := Assertion)
    have no : asset γ (some (j,x)) ∗ asset γ (some (j,x)) ⊢ False := asset.exclusive
    exact (sep_emp.mpr.trans (sep_mono fake fake)).trans no
  · intro fake
    unfold Take at fake
    change V.own γ s h ∗ (V.hold γ d (some j) ∗ asset γ (some (j,x))) ⊢ False
    iintro ⟨D,S,A⟩
    ihave ⟨-,B⟩ := fake $$ [$D $S]
    iapply asset.exclusive $$ [$A $B]

#print axioms provider
#print axioms gatherManual
#print axioms gatherMatched
#print axioms assemble
#print axioms direct
#print axioms matcher
#print axioms adapter
#print axioms both
#print axioms other
#print axioms install
#print axioms openB
#print axioms openC
#print axioms callB
#print axioms callC
#print axioms linkC
#print axioms directB
#print axioms directC
#print axioms matcherB
#print axioms matcherC
#print axioms adapterB
#print axioms adapterC
#print axioms bothB
#print axioms bothC
#print axioms wrongAdapter
#print axioms missingPermission
end Theseus.Tests.MatchUnique
