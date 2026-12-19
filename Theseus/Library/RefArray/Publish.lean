import Theseus.Library.RefArray.Ownership

/-! An arbitrary automatic pointer array supplies storage for one
aggregate. The client keeps its allocation ticket while the array
borrows exactly the ordered pointer slots. -/
noncomputable section
namespace Theseus.Library.RefArray
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {p : Program} {V : View α} {f : Local} {d : Template} {E : Element α}
  {γ : GName} {m : Memory} {b : Block} {xs : List α} {es : List Expr}
  {k : Code} {vs : Stack} {R : Assertion} {Φ : Post}

def Local.receipt (γ : GName) (f : Local) (d : Template) :=
  iprop(owner γ f.extent .auto d.ptr d.capacity ∗ tickets γ (f.entries d))

structure Initial (p : Program) (f : Local) (d : Template) (E : Element α)
    (xs : List α) (es : List Expr) : Prop where
  names : f.data.id ≠ f.name
  nz : f.extent ≠ 0
  runtime : f.data.before.constantFloor = none
  room : f.extent + 3 ≤ 2^31
  capacity : 0 < d.capacity ∧ d.capacity < 2^32
  handles : Handles f.data.before d (f.site d) E xs
  args : Pointers.Clauses p f.data es (xs.map E.loc)

theorem Local.installed (f : Local) (d : Template) (b : Block)
    (j : Nat) (lt : j < (f.data.install b).blocks.size) :
    (f.after d b).blocks[j]? = (f.data.install b).blocks[j]? := by
  by_cases old : j < f.extent
  · rw [Local.prior old]
    unfold Local.extent at old
    simp [Automatic.Site.install,Array.getElem?_push,Nat.ne_of_lt old]
  have eq : j = f.extent := by
    change j < (f.data.blocks.push _).size at lt
    rw [Array.size_push] at lt
    unfold Local.extent at *
    omega
  rw [eq,Local.bufferAt]
  exact (f.data.present _).symm

theorem Initial.issue (setup : Setup p d V E) (h : Initial p f d E xs es) :
    heap γ f.data.before ⊢ |==> (heap γ (f.after d (storage d E xs)) ∗
      V.own γ (f.site d) E xs ∗ f.receipt γ d) := by
  have grant := Pointers.issue (t := d.type) (γ := γ) (xs := xs.map E.loc) h.nz h.runtime
  rw [List.length_map,h.handles.length,List.map_map] at grant
  rw [setup.borrow]
  change iprop(heap γ f.data.before ⊢ |==> (heap γ (f.after d (storage d E xs)) ∗
    region γ f.data.addr 0 (.ptr d.type) (xs.map (Value.ptr ∘ E.loc)) ∗
    owner γ f.data.blocks.size .auto (.ptr d.type) d.capacity ∗ tickets γ (f.entries d)))
  iintro W
  imod grant $$ W with ⟨W,O,S⟩
  have object := Local.issue_entries (γ := γ) (b := storage d E xs) (d := d) h.runtime
  change iprop(heap γ (Pointers.after f.data d.type (xs.map E.loc)) ⊢ |==>
    (heap γ (f.after d (storage d E xs)) ∗ tickets γ (f.entries d))) at object
  imod object $$ W with ⟨W,T⟩
  imodintro
  iframe

theorem Initial.publish (setup : Setup p d V E) (h : Initial p f d E xs es)
    (arr loc useAt : String)
    (next : ∀ out, out = f.after d (storage d E xs) →
      V.live out d (f.site d) → Handles out d (f.site d) E xs →
      iprop(heap γ out ∗ V.own γ (f.site d) E xs ∗ f.receipt γ d ∗ R ⊢ wp p (.live k vs out) [] Φ)) :
    heap γ f.data.before ∗ R ⊢ wp p (.live
      (.exec (Pointers.statement f.data.id arr d.type es) :: .exec (f.init d loc useAt) :: k)
      vs f.data.before) [] Φ := by
  have cap := h.capacity
  have len := h.handles.length
  have room := h.room
  have args := Pointers.execute (t := d.type) (loc := arr) h.nz
    (by change f.extent < 2^31; omega) (by rw [List.length_map,len]; omega)
    (by rw [List.length_map,len]; omega) h.args
  obtain ⟨decl,live⟩ := setup.init f xs loc useAt h.names h.nz room len h.runtime
  have carry : Handles (f.after d (storage d E xs)) d (f.site d) E xs :=
    h.handles.preserve (fun _ lt _ => Local.prior lt) (Local.runtime h.runtime)
  apply (args _ _).wp
  apply (decl _ _).wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,F⟩
  imod h.issue setup $$ W with ⟨W,H,O⟩
  imodintro
  iapply next _ rfl live carry $$ [$W $H $O $F]

end Theseus.Library.RefArray
