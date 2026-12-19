import Theseus.Framework.BorrowedExit

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

open Logic.Indexed.Automatic
variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

def code (ss : List Stmt) := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

def Plan (p : Program) (api : Protocol α) (s : Scope) (n : Nat)
    (ds : List (Asset α)) (ss : List Stmt) (answer : Int) :=
  Contract p api → ∀ γ m, Context api.family m s n ds →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢
      wp p (.live (code ss) [] m) [] (post answer))

theorem verify (spec : Contract p api)
    (entry : initial p = .live [.exec (.block ss),.endCall "main" .int] [] {})
    (body : Plan p api {} ({} : Memory).blocks.size [] ss answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have h : Context api.family ({} : Memory).enter {} ({} : Memory).blocks.size [] := by
    refine ⟨rfl,rfl,rfl,Nat.one_ne_zero,by simp,?_⟩
    intro i b hb
    have lt : i < 1 := (Array.getElem?_eq_some_iff.mp hb).choose
    obtain rfl : i = 0 := by omega
    cases hb
  have proof := body spec γ _ h
  rw [Wallet] at proof
  refine BIBase.Entails.trans of_scalar (BIBase.Entails.trans ?_ proof)
  have enter : heap γ {} ⊢ heap γ ({} : Memory).enter := heap.transport (fun _ _ h => h) rfl
  iintro W
  ihave W := enter $$ W
  iframe

def site (m : Memory) (s : Scope) (id : String) : Site := ⟨id,m.blocks,s,[{}]⟩

theorem Context.before (h : Context F m s n ds) (id : String) :
    (site m s id).before = m := by simp [site,Site.before,← h.scopes]

theorem Context.add (h : Context F m s n ds) {u : Block}
    (simple : Library.ScalarExit.Simple u) (size : u.size = xs.length) (pure : u.arraySite = none) :
    Context F ((site m s id).install u) (declare s id n) (n+1) (.data n xs::ds) := by
  let out := (site m s id).install u
  have prior : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
    intro j hj
    simp [out,site,Site.install,Array.getElem?_push,Nat.ne_of_lt hj]
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,h.scopes,out,site,Site.install] using h.runtime
  have self : out.blocks[n]? = some (some u) := by rw [← h.size]; exact Site.present _ _
  refine ⟨by simp [site,Site.install,Site.addr,declare,atSlot,h.size],rt,
    by simp [site,Site.install,h.size],Nat.succ_ne_zero _,?_,?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | mem
    · exact ⟨h.positive,u,self,simple,size,pure⟩
    exact (h.valid _ mem).extend rt prior
  · intro j b hb
    by_cases hit : j = n
    · exact ⟨_,.head _,hit⟩
    have lt : j < n+1 := by
      have seen := (Array.getElem?_eq_some_iff.mp hb).choose
      simpa [site,Site.install,h.size] using seen
    obtain ⟨a,mem,slot⟩ := h.cover j b ((prior j (by rw [h.size]; omega)).symm.trans hb)
    exact ⟨a,.tail _ mem,slot⟩

theorem Plan.array (positive : 0 < j) (bound : j < 2^32) (room : n < 2^31)
    (tail : Plan p api (declare s id n) (n+1) (.data n (List.replicate j 0)::ds) ss answer) :
    Plan p api s n ds (Site.zeros id loc j::ss) answer := by
  intro spec γ m h
  let t := site m s id
  have nz : t.blocks.size ≠ 0 := h.size.symm ▸ h.positive
  have space : t.blocks.size < 2^31 := h.size.symm ▸ room
  have exec := Site.declareZeros (s := t) (p := p) (loc := loc) nz space bound positive
  have issue := Site.zeroIssue (s := t) (γ := γ) (n := j) nz
    (by rw [show t.before = m from h.before _]; exact h.runtime)
  rw [show t.before = m from h.before _] at exec issue
  have ctx := h.add (id := id) (u := Site.active j ∅) (xs := List.replicate j 0)
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ (List.length_replicate ..).symm rfl
  have proof := tail spec γ _ ctx
  rw [Wallet,Token,List.length_replicate] at proof
  rw [← h.size] at proof
  rw [show atSlot m.blocks.size = t.addr from rfl,show m.blocks.size = t.blocks.size from rfl] at proof
  apply To.wp (exec (code ss) [])
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,F⟩
  imod issue $$ W with ⟨W,O,A⟩
  imodintro
  iapply proof
  iframe

theorem Plan.scalar (fits : Fits z) (room : n < 2^31)
    (tail : Plan p api (declare s id n) (n+1) (.data n [z]::ds) ss answer) :
    Plan p api s n ds (Site.localInt id loc z::ss) answer := by
  intro spec γ m h
  let t := site m s id
  have nz : t.blocks.size ≠ 0 := h.size.symm ▸ h.positive
  have space : t.blocks.size < 2^31 := h.size.symm ▸ room
  have exec := Site.declareInt (s := t) (p := p) (loc := loc) nz space fits
  have issue := Site.intIssue (s := t) (γ := γ) (z := z) nz
    (by rw [show t.before = m from h.before _]; exact h.runtime)
  rw [show t.before = m from h.before _] at exec issue
  have ctx := h.add (id := id) (u := t.liveInt z) (xs := [z])
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ rfl rfl
  have proof := tail spec γ _ ctx
  rw [Wallet,Token,← h.size] at proof
  rw [show atSlot m.blocks.size = t.addr from rfl,show m.blocks.size = t.blocks.size from rfl] at proof
  apply To.wp (exec (code ss) [])
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,F⟩
  imod issue $$ W with ⟨W,O,A⟩
  imodintro
  iapply proof
  iframe

end Theseus.Framework.Borrowed
