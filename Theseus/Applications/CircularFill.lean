import Theseus.Applications.CircularInsert

/-! A decreasing counter and an exact budget. The continuation receives
    the modeled sequence after every push, including overwrites. -/
noncomputable section
namespace Theseus.Applications.Circular.Loops
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {m : Memory}
  {n j : Nat} {γ : GName} {x : Int} {xs : List Int}

theorem complete (api : Operations p V) (recover : Recover V A)
    (f : Counter) (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (h : Filling f n j m) (live : V.live (fresh f.u f.o n).site n m) (held : A.held (fresh f.u f.o n) m)
    (r : Nat) (pos : Fits x) (top : Fits f.hi) (limit : Fits (f.hi+1))
    (last : x + r = f.hi+1) (room : m.blocks.size + spent n r xs x ≤ 2^31)
    (next : ∀ out ev, Base f.u f.o n out → V.live (fresh f.u f.o n).site n out → A.held (fresh f.u f.o n) out →
      out.blocks.size = m.blocks.size + spent n r xs x →
      iprop(heap γ out ∗ rights f.u f.o V γ n (insertMany n r xs x) ⊢
        wp p (.live (code tail) [] out) ev Φ)) :
    heap γ m ∗ carried f V γ n j xs x ⊢ wp p (.live (head f tail) [] m) hist Φ := by
  induction r generalizing m x xs hist with
  | zero =>
    have stop : x = f.hi+1 := by omega
    subst x
    obtain ⟨held',live'⟩ := h.keep recover held live
    have size : (finished f n j m).blocks.size = m.blocks.size := Dynamic.released_size _ _
    have done := next _ hist h.close live' held' (by rw [size]; rfl)
    unfold rights at done
    have transport : heap γ (Dynamic.released m j) ⊢ heap γ (finished f n j m) :=
      heap.transport (fun _ _ hb => hb) rfl
    have retire := Scalar.release (γ := γ) (x := f.hi+1) h.index (V.range live).runtime
    unfold ownedInt at retire
    unfold carried
    iintro ⟨H,B,I,O,D⟩
    ihave %fact := Indexed.agreement $$ [$H $I]
    obtain ⟨b,slot⟩ := fact
    have guard := test (p := p) f top h.name slot
    rw [ite_eq_right (by omega : ¬ f.hi+1 ≤ f.hi)] at guard
    let choice := Instr.choose (guardExpr f).info
      (loopBody (guardExpr f) (insertion f) (increase f)) [] :: .leave :: code tail
    have exit : To p (.live (head f tail) [] m) (.live (code tail) [] (finished f n j m)) :=
      (guard choice []).trans (To.step (u := .live (.leave :: code tail) [] m) rfl rfl h.leave)
    iapply exit.wp wp_update
    imod retire $$ [$H $D $I] with H
    imodintro
    ihave H := transport $$ H
    dsimp only [insertMany] at done
    iapply done $$ [$H $B $O]
  | succ r ih =>
    simp only [spent,insertMany] at room next
    have fit : Fits (x+1) := by unfold Fits at *; omega
    refine iteration api recover f top tail hist Φ h live held (by omega) fit (by omega) ?_
    intro mid ev h' live' held' size
    exact ih ev h' live' held' fit (by omega) (by omega)
      (fun out events ctx active attached bound => next out events ctx active attached (by omega))

theorem fill (api : Operations p V) (recover : Recover V A)
    (f : Counter) (tail : List Stmt) (hist : Logic.Word) (Φ : Post)
    (ctx : Base f.u f.o n m) (live : V.live (fresh f.u f.o n).site n m) (held : A.held (fresh f.u f.o n) m)
    (ne : f.o ≠ f.t) (pos : Fits f.lo) (top : Fits f.hi) (limit : Fits (f.hi+1))
    (order : f.lo ≤ f.hi+1)
    (room : m.blocks.size + 1 + spent n (rounds f.lo f.hi) xs f.lo ≤ 2^31)
    (next : ∀ out ev, Base f.u f.o n out → V.live (fresh f.u f.o n).site n out → A.held (fresh f.u f.o n) out →
      out.blocks.size = m.blocks.size + 1 + spent n (rounds f.lo f.hi) xs f.lo →
      iprop(heap γ out ∗ rights f.u f.o V γ n (insertMany n (rounds f.lo f.hi) xs f.lo) ⊢
        wp p (.live (code tail) [] out) ev Φ)) :
    heap γ m ∗ rights f.u f.o V γ n xs ⊢
      wp p (.live (code (filling f :: tail)) [] m) hist Φ := by
  let s : Automatic.Site := ⟨f.t,m.blocks,{},m.scopes⟩
  let out := s.install (s.liveInt f.lo)
  have bound : 8 < m.blocks.size := A.bound held
  have nz : s.blocks.size ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (by decide) bound)
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := s.installed_prior _
  have sz : out.blocks.size = m.blocks.size + 1 := by simp [out,Automatic.Site.install,s]
  have rt : out.constantFloor = none := (V.range live).runtime
  have h : Filling f n m.blocks.size out := by
    refine ⟨?_,ne,⟨bound,s.liveInt f.lo,s.present _,⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩,
      ctx.cover.add sz prior⟩
    simp only [out,Automatic.Site.install,s,ctx.scopes]
    rfl
  have decl := Automatic.Site.declareInt (p := p) (loc := f.init) (z := f.lo) nz
    (by change m.blocks.size < 2^31; omega) pos
  have path : To p (.live (code (filling f :: tail)) [] m) (.live (head f tail) [] out) :=
    Arguments.block.trans ((decl _ _).trans (Segment.one rfl rfl))
  have issue := Automatic.Site.intIssue (z := f.lo) (γ := γ) nz (V.range live).runtime
  have enter : heap γ m ⊢ heap γ s.before :=
    heap.transport (fun _ _ hb => hb) (V.range live).runtime
  have loop := complete (xs := xs) (x := f.lo) api recover f tail hist Φ h (V.extend live prior rt)
    (A.extend held prior) (rounds f.lo f.hi) pos top limit (by unfold rounds; omega) (by omega)
    (fun mid ev h' live' held' size => next mid ev h' live' held' (by omega))
  unfold carried at loop
  simp only [slice,Automatic.Site.addr,s] at issue
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  unfold rights
  iintro ⟨H,B,O⟩
  ihave H := enter $$ H
  imod issue $$ H with ⟨H,D,I,-⟩
  imodintro
  iapply loop $$ [$H $B $I $O $D]

theorem rangeLoop {u o t init check stop inc idx op arg : String} {lo hi : Int}
    {budget : Nat} {ss : List Stmt} {answer : Int}
    (api : Operations p V) (recover : Recover V A)
    (ne : o ≠ t) (pos : Fits lo) (top : Fits hi) (limit : Fits (hi+1)) (order : lo ≤ hi+1)
    (room : budget + 1 + spent n (rounds lo hi) xs lo ≤ 2^31)
    (next : Run p (focus V A u o n) (insertMany n (rounds lo hi) xs lo) none
      (budget + 1 + spent n (rounds lo hi) xs lo) ss answer) :
    Run p (focus V A u o n) xs none budget
      (filling ⟨u,o,t,lo,hi,init,check,stop,inc,idx,op,arg⟩ :: ss) answer := by
  intro γ m hist ready ctx sz
  subst budget
  refine fill api recover ⟨u,o,t,lo,hi,init,check,stop,inc,idx,op,arg⟩ ss hist (post answer)
    ctx ready.live ready.held ne pos top limit order room ?_
  intro out ev env live held size
  exact next γ out ev ⟨held,live,env.receiver⟩ env size

end Theseus.Applications.Circular.Loops
