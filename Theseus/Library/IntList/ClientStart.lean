import Theseus.Library.IntList.ClientPlaces

/-! Enter main and publish the caller's three automatic objects using
only public declarations. The terminal continuation requires evidence
that every live block has gone before the main call finishes. -/
noncomputable section
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)
def ending : Code := [.jump .ret,.endCall "main" .int]
def normal : Code := [.leave,.endCall "main" .int]

def Finish (p : Program) (γ : GName) (answer : Int) (post : Logic.Post) :=
  ∀ (out : Memory) (events : Word), out.scopes = [{}] → reclaimed out →
    iprop(heap γ out ⊢ wp p (.live ending [.num answer] out) events post)

def Complete (p : Program) (answer : Int) :=
  ∀ (γ : GName) (post : Logic.Post), Finish p γ answer post →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] post)

def Goal (p : Program) (V : View) (γ : GName) (m : Memory) (f : File) (r : Places)
    (xs ys : List Node) (old : Int) (k : Code) (post : Logic.Post) :=
  iprop(heap γ m ∗ V.own γ (r.a f) xs ∗ V.own γ (r.b f) ys ∗
    owner γ r.result .auto .int 1 ∗ integer γ r.out 0 old ⊢ wp p (.live k [] m) [] post)

variable {p : Program} {V : View} {m : Memory} {γ : GName} {f : File} {r : Places}
  {answer old : Int} {post : Logic.Post} {k : Code} {obj : Fresh} {F : Assertion}

theorem Complete.verified (run : Complete p answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  apply run
  intro out events sc _
  have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

private theorem construct (spec : Spec p V) (pos : String)
    (before : obj.before = m) (rt : m.constantFloor = none) (guard : m.blocks[0]? = some none)
    (room : obj.bs.size + 3 ≤ 2^31)
    (next : ∀ out, Created obj out → V.live out obj.site [] →
      iprop(heap γ out ∗ V.own γ obj.site [] ∗ F ⊢ wp p (.live k [] out) [] post)) :
    heap γ m ∗ F ⊢ wp p (.live (.exec (decl obj.id pos) :: k) [] m) [] post := by
  subst m
  have rule := spec.construct obj γ (info ty pos) k [] rt guard rfl room
  refine BIBase.Entails.trans ?_ ((rule.frame F).use (hist := []) (post := post) ?_)
  · iintro ⟨W,F⟩
    iframe
  intro e out ev
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,born,live⟩ := facts
  simp only [resume,List.append_nil]
  iapply next out born live $$ [$W $H $F]

theorem start (spec : Spec p V) (names : f.Distinct) (fits : Fits old)
    (next : ∀ out r, Context V out f r [] [] → out.blocks.size = 1+3+3+1 →
      Goal p V γ out f r [] [] old k post) :
    initialWorld γ (.live [] [] {}) ⊢ wp p (.live
      (.exec (f.constructor 4 f.a) :: .exec (f.constructor 5 f.b) ::
        .exec (f.output old) :: k) [] ({} : Memory).enter) [] post := by
  let init := ({} : Memory).enter
  have issue : initialWorld γ (.live [] [] {}) ⊢ heap γ init ∗ emp := by
    change iprop(world γ {} ⊢ heap γ init ∗ emp)
    have keep : heap γ {} ⊢ heap γ init := heap.transport (fun _ _ h => h) rfl
    iintro W
    ihave W := of_scalar.trans keep $$ W
    iframe
  refine issue.trans (construct (obj := first f) spec (f.pos 4 11) rfl rfl rfl (by change 1+3 ≤ 2^31; decide) ?_)
  intro m one left
  have size : m.blocks.size = 1+3 := one.size
  refine construct (obj := second f m) spec (f.pos 5 11) (second_before one) one.runtime
    (V.guard left) (by change m.blocks.size + 3 ≤ 2^31; omega) ?_
  intro out two right
  let loc := cell f m out
  have size' : out.blocks.size = m.blocks.size + 3 := two.size
  have nz : loc.blocks.size ≠ 0 := by change out.blocks.size ≠ 0; omega
  have room : loc.blocks.size < 2^31 := by change out.blocks.size < 2^31; omega
  have run := Automatic.Site.declareInt (s := loc) (p := p) (loc := f.pos 6 13) nz room fits k []
  have atSite : loc.before = out := cell_before two
  have rt : loc.before.constantFloor = none := by rw [atSite]; exact two.runtime
  have alloc := Automatic.Site.intIssue (s := loc) (γ := γ) (z := old) nz rt
  rw [atSite] at run alloc
  apply run.wp
  refine BIBase.Entails.trans ?_ wp_update
  have count : (loc.install (loc.liveInt old)).blocks.size = 1+3+3+1 := by
    simp [loc,cell,Automatic.Site.install,size',size]
  have cont := next _ _ (declared (z := old) names one left two right) count
  dsimp only [Goal,cell,positions,Places.a,Places.b,Places.out,Fresh.site,first,second] at cont
  dsimp only [slice,Automatic.Site.addr,loc,cell,first,second] at alloc
  iintro ⟨W,B,A,-⟩
  imod alloc $$ W with ⟨W,O,X,-⟩
  imodintro
  dsimp only [loc,cell,first,second,Fresh.site]
  iapply cont $$ [$W $A $B $O $X]

end Theseus.Library.IntList.Caller
