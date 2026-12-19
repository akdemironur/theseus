import Theseus.Applications.ChainCallerFinish
import Theseus.Library.Queue.ClientArray

/-! Fresh declarations add slots to the front of the lexical inventory.
Every previous slot is framed without knowing the predecessor's type. -/
noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}

def instanceAt (id : String) (n : Nat) : Binding := .chain ⟨id,n⟩ []

theorem introduced {a : Binding} {cost : Nat} (valid : (table V).valid out a)
    (size : out.blocks.size = m.blocks.size + cost)
    (same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (owned : ∀ j b, m.blocks.size ≤ j → out.blocks[j]? = some (some b) → j ∈ a.owned) :
    Patch (table V).book [] [a] m out cost := by
  refine ⟨?_,size,fun j h _ => same j h,?_,fun j b h live => ⟨a,.head _,owned j b h live⟩⟩
  · intro b mem
    obtain rfl := List.mem_singleton.mp mem
    exact valid
  · rintro j ⟨a,mem,_⟩
    cases mem

theorem schedule (ok : Frame (table V).book us rest n m) (id : String) :
    (Fresh.mk m.blocks id ((table V).scope us) rest).scheduled =
      (table V).scope (instanceAt id n :: us) := by
  have prior : ∀ a ∈ us, a.root < m.blocks.size :=
    fun a h => (table V).book.bound (ok.live a h) a.contains
  have keep : ((table V).scope us).exits.filter
      (·.2 != .loc ⟨m.blocks.size,0⟩) = ((table V).scope us).exits := by
    apply List.filter_eq_self.mpr
    intro pair mem
    obtain ⟨a,ha,h⟩ := List.mem_filterMap.mp mem
    unfold Table.pending at h
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp h
    change (!(a.root == m.blocks.size && (0 : Nat) == 0)) = true
    simp [Nat.ne_of_lt (prior _ ha)]
  simp only [Fresh.scheduled,Memory.schedule,Fresh.named,Fresh.site,Site.loc,keep,List.erase_cons_head]
  rw [← ok.size]
  rfl

theorem declare (construct : Construct p V)
    (disjoint : (table V).separate (instanceAt id n :: us))
    (order : (table V).ordered (instanceAt id n :: us))
    (type : i.ty = ty) (space : n + 3 ≤ 2^31) :
    Command (table V).book p us n
      (.seq [.decl ⟨id,ty,false⟩ (.construct i ctorName [])]) (instanceAt id n :: us) 3 := by
  intro m rest γ k ok _
  let f := Fresh.mk m.blocks id ((table V).scope us) rest
  have before : f.before = m := by
    have scopes : m.scopes = (table V).scope us :: rest := ok.scopes
    simp only [f,Fresh.before,← scopes]
  have rule := construct f γ i k [] (by rw [before]; exact ok.runtime)
    (by rw [before]; exact ok.zero) type (by change m.blocks.size + 3 ≤ _; rwa [ok.size])
  rw [before] at rule
  refine Table.transact (old := []) (new := [instanceAt id n]) (zs := us)
    ok (.refl _) (.refl _) disjoint order ?_
  intro _
  refine Rule.consequence rule .rfl ?_
  intro exit out ev
  unfold Table.effect
  iintro ⟨%facts,H⟩
  obtain ⟨rfl,rfl,done,live⟩ := facts
  isplitl []
  · ipureintro
    refine ⟨rfl,rfl,done.scopes.trans (congrArg (· :: rest) (schedule ok id)),done.runtime,?_⟩
    rw [← ok.size]
    refine introduced live done.size done.other ?_
    intro j b ge alive
    have lt := (Array.getElem?_eq_some_iff.mp alive).choose
    have size : out.blocks.size = m.blocks.size + 3 := done.size
    have ne : j ≠ m.blocks.size+2 := by
      rintro rfl
      cases alive.symm.trans done.retired
    exact Binding.owns.mpr (.inl (show m.blocks.size ≤ j ∧ j ≤ m.blocks.size+1 from by omega))
  rw [← ok.size]
  simp only [Table.bundle,table,instanceAt,f,Fresh.site]
  iframe

theorem scalar (_ : Spec p V)
    (disjoint : (table V).separate (.output id n x :: us))
    (order : (table V).ordered (.output id n x :: us))
    (fit : Fits x) (room : n < 2^31) :
    Command (table V).book p us n
      (.seq [.decl ⟨id,.int,false⟩ (.lit ⟨.int,.prvalue,pos⟩ x)]) (.output id n x :: us) 1 := by
  intro m rest γ k ok _
  let site := Indexed.Automatic.Site.mk id m.blocks ((table V).scope us) rest
  let out := site.install (site.liveInt x)
  have before : site.before = m := by
    have scopes : m.scopes = (table V).scope us :: rest := ok.scopes
    simp only [site,Indexed.Automatic.Site.before,← scopes]
  have go := Indexed.Automatic.Site.declareInt (p := p) (s := site) (loc := pos) ok.nz
    (by change m.blocks.size < _; rwa [ok.size]) fit k []
  have obtainSlot := Indexed.Automatic.Site.intIssue (γ := γ) (z := x)
    (s := site) ok.nz (by rw [before]; exact ok.runtime)
  rw [before] at go obtainSlot
  refine Table.transact (old := []) (new := [.output id n x]) (zs := us)
    ok (.refl _) (.refl _) disjoint order ?_
  intro _
  refine Rule.lift (exit := .fall) (out := out) go ?_
  unfold Table.effect
  iintro ⟨W,-⟩
  imod obtainSlot $$ W with ⟨W,O,X⟩
  imodintro
  unfold out
  iframe W
  rw [← ok.size]
  isplitl []
  · ipureintro
    have rt : out.constantFloor = none := by
      change site.before.constantFloor = none
      rw [before]; exact ok.runtime
    have size : out.blocks.size = m.blocks.size + 1 := Array.size_push _
    have same : ∀ j, j < m.blocks.size → out.blocks[j]? = m.blocks[j]? := by
      intro j lt
      simp [out,site,Indexed.Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt lt]
    refine ⟨rfl,rfl,rfl,rt,introduced ?_ size same ?_⟩
    · exact ⟨⟨_,site.present _,⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩,
        (same 0 (Nat.pos_of_ne_zero ok.nz)).trans ok.zero,rt⟩
    · intro j b ge alive
      have lt : j < out.blocks.size := (Array.getElem?_eq_some_iff.mp alive).choose
      exact List.mem_singleton.mpr (by omega)
  have take : slice γ site.addr 0 [x] ⊢ integer γ ⟨m.blocks.size,0⟩ 0 x := by
    simp only [slice,site,Indexed.Automatic.Site.addr]
    iintro ⟨X,-⟩
    iexact X
  ihave H := take $$ X
  simp only [Table.bundle,table,output]
  iframe

end Theseus.Applications.Lists
