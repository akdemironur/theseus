import Theseus.Applications.OwnerUpdate

noncomputable section
namespace Theseus.Applications.Owning
open Logic Logic.Indexed Library Library.Unique Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {γ : GName} {m mid out : Memory} {rest : List Scope}
  {xs ys zs old new : List Item} {n a cost : Nat} {W : Nat → Prop}
  {s : Site} {h r : Holding} {x : Int} {j : Nat} {f : Fresh}
  {i l o k u : Info} {id src : String} {e : Expr} {code : Code}

def destination (m : Memory) (xs : List Item) (rest : List Scope) (id : String) : Fresh :=
  ⟨m.blocks,id,lexical xs,rest⟩

theorem before (c : Frame (interface V) xs rest n m) (id : String) :
    (destination m xs rest id).before = m := by
  have scopes : m.scopes = lexical xs :: rest := c.scopes
  simp only [destination,Fresh.before,← scopes]

theorem shadow (id : String) (found : selected src s xs) (ne : src ≠ id) :
    (destination m xs rest id).destination.lookup src = .ok (.loc s.loc) := by
  obtain ⟨rfl,known⟩ := found
  simp [destination,Fresh.destination,Fresh.named,Memory.lookup,List.lookup,
    beq_eq_false_iff_ne.mpr ne,known]
  rfl

theorem declaration (c : Frame (interface V) xs f.rest n f.before)
    (first : xs.Perm (old ++ zs)) (last : ys.Perm (new ++ zs))
    (apart : Separate (interface V) old zs)
    (installed : Created f mid out cost W)
    (active : V.valid out (f.site mid) h) (tail : V.liveItems out new)
    (names : lexical xs = lexical ys) (count : mid.blocks.size = f.bs.size + a)
    (same : ∀ j, j < f.bs.size → ¬owns old j → out.blocks[j]? = f.bs[j]?)
    (kept : ∀ j, owns old j → owns (⟨f.site mid,h⟩ :: new) j)
    (added : ∀ j b, f.bs.size ≤ j → j < mid.blocks.size → out.blocks[j]? = some (some b) →
      owns (⟨f.site mid,h⟩ :: new) j) :
    Frame (interface V) (⟨f.site mid,h⟩::ys) f.rest (n+(a+cost)) out := by
  have keys : f.sc = lexical xs := (List.cons.inj c.scopes).1
  have prior : ∀ i ∈ xs, i.site.root < f.bs.size :=
    fun i mem => V.in_bounds (s := i.site) (m := f.before) (c.live _ mem).1 (.inl rfl)
  have scopes : out.scopes = lexical (⟨f.site mid,h⟩::ys) :: f.rest := by
    rw [installed.scopes,f.lexical keys prior mid h]
    have eq1 := congrArg Scope.names names
    have eq2 := congrArg Scope.owned names
    have eq3 := congrArg Scope.exits names
    simp only [lexical,List.map_cons] at eq1 eq2 eq3 ⊢
    rw [eq1,eq2,eq3]
  refine c.update (new := Item.mk (f.site mid) h :: new) first (.cons _ last) apart scopes installed.runtime
    ⟨List.forall_mem_cons.mpr ⟨active,tail⟩,?_,same,fun j was => .inl (kept j was),?_⟩
  · rw [installed.size,count,Nat.add_assoc]
    rfl
  intro j b lo present
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  rcases Nat.lt_trichotomy j mid.blocks.size with lt | eq | gt
  · exact added j b lo lt present
  · exact ⟨_,.head _,.inl (.inr eq)⟩
  · cases present.symm.trans (installed.retired _ gt bound)

theorem initializedAt (c : Frame (interface V) xs f.rest n f.before)
    (init : Created f mid out cost (fun _ => False))
    (active : V.valid out (f.site mid) h) (count : mid.blocks.size = f.bs.size + a)
    (prior : ∀ j, j < f.bs.size → mid.blocks[j]? = f.bs[j]?)
    (extra : ∀ j, f.bs.size ≤ j → j < mid.blocks.size → j = f.bs.size ∨ targetOf h = some j) :
    Frame (interface V) (⟨f.site mid,h⟩::xs) f.rest (n+(a+cost)) out := by
  refine declaration (old := []) (new := []) (zs := xs) c (.refl _) (.refl _) ?_ init active
    (by simp [View.liveItems]) rfl count ?_ ?_ ?_
  · rintro j ⟨_,mem,_⟩
    cases mem
  · intro j lt _
    exact (init.other j (by omega) (Nat.ne_of_lt lt) id).trans (prior j lt)
  · rintro j ⟨_,mem,_⟩
    cases mem
  · intro j _ lo hi _
    exact ⟨_,.head _,(extra j lo hi).imp_left (fun eq => .inl eq)⟩

theorem simple (c : Frame (interface V) xs f.rest n f.before)
    (run : Rule γ p (.live (.exec eStmt :: code) [] f.before) f.before iprop(emp) code []
      (created V γ f mid cost h)) (count : mid.blocks.size = f.bs.size + a)
    (prior : ∀ j, j < f.bs.size → mid.blocks[j]? = f.bs[j]?)
    (extra : ∀ j, f.bs.size ≤ j → j < mid.blocks.size → j = f.bs.size ∨ targetOf h = some j) :
    Rule γ p (.live (.exec eStmt :: code) [] f.before) f.before (V.items γ xs) code []
      (result (interface V) (⟨f.site mid,h⟩::xs) f.rest (n+(a+cost)) γ .fall) := by
  refine Rule.consequence (run.frame (V.items γ xs)) ?_ ?_
  · iintro H
    iframe
  intro exit out word
  dsimp only [created,result,interface,View.items]
  iintro ⟨⟨%facts,A⟩,T⟩
  obtain ⟨rfl,rfl,step,ok⟩ := facts
  iframe A T
  ipureintro
  exact ⟨rfl,rfl,initializedAt c step ok count prior extra⟩

theorem empty (call : Empty p V) (type : i.ty = Unique.ty) (space : n+3 ≤ 2^31) :
    Command (interface V) p xs n
      (.seq [.decl ⟨id,Unique.ty,false⟩ (.construct i emptyName [])])
      (⟨⟨id,n,n+1⟩,none⟩::xs) 3 := by
  intro m rest γ k c _
  let f := destination m xs rest id
  have eq : f.before = m := before c id
  have ok : Frame (interface V) xs f.rest n f.before := by rw [eq]; exact c
  have rule := call.declare (γ := γ) (f := f) (k := k) (vs := []) type ok.nz ok.runtime
    (show m.blocks.size + 3 ≤ 2^31 by rwa [c.size])
  have path := simple (a := 1) ok rule (Array.size_push _)
    (fun _ lt => f.prior lt) (fun _ lo hi => .inl (by simp [Fresh.destination] at hi; omega))
  have name : f.site f.destination = ⟨id,n,n+1⟩ := by
    simp [Fresh.site,Fresh.destination,f,destination,c.size]
  rw [eq,name] at path
  exact path

theorem fresh (call : Adopt p V) (type : i.ty = Unique.ty)
    (scalar : o.ty = .ptr .int) (lit : l.ty = .int) (fits : Fits x) (space : n+5 ≤ 2^31) :
    Command (interface V) p xs n
      (.seq [.decl ⟨id,Unique.ty,false⟩
        (.construct i adoptName [.newObj o none (some (.lit l x))])])
      (⟨⟨id,n,n+2⟩,some (n+1,x)⟩::xs) 5 := by
  intro m rest γ k c _
  let f := destination m xs rest id
  have eq : f.before = m := before c id
  have ok : Frame (interface V) xs f.rest n f.before := by rw [eq]; exact c
  have rule := call.fresh (γ := γ) (f := f) (k := k) (vs := []) type scalar (computed lit fits)
    ok.nz ok.runtime (show m.blocks.size + 5 ≤ 2^31 by rwa [c.size])
  have add := Dynamic.scalar_allocated x (m := f.destination) (by simp [Fresh.destination])
    (f.pending ok.nz ok.runtime).runtime
  have count : (initialized f x).blocks.size = f.bs.size + 2 := by
    simp [initialized,Dynamic.install,Fresh.destination]
  have path := simple ok rule count
    (fun _ lt => (add.prior _ (by simp [Fresh.destination]; omega)).trans (f.prior lt))
    (fun j lo hi => by
      by_cases atRoot : j = f.bs.size
      · exact .inl atRoot
      · right
        change some f.destination.blocks.size = some j
        simp [Fresh.destination]; omega)
  have name : f.site (initialized f x) = ⟨id,n,n+2⟩ := by
    simp [Fresh.site,initialized,Dynamic.install,Fresh.destination,f,destination,c.size]
  have val : initialValue f x = some (n+1,x) := by
    simp [initialValue,Fresh.destination,f,destination,c.size]
  rw [eq,name,val] at path
  exact path

end Theseus.Applications.Owning
