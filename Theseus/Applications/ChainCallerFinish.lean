import Theseus.Applications.ChainCallerModel

/-! Retire list inventories through the public destructor and return
the scalar output slot only when physical cleanup reaches its exit. -/
noncomputable section
namespace Theseus.Applications.Lists
open Logic Logic.Indexed Library Library.IntList Framework.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {V : View} {p : Program} {m mid out : Memory} {s : Site} {xs : List Node}
  {n j z : Nat} {x y old : Int} {i l o t : Info} {id arg pos : String} {e : Expr}
  {γ : GName} {rest : List Scope} {k : Code} {vs : Stack} {us ws rs : List Binding}

theorem gone (done : Destroyed s xs m out) (zero : out.blocks[0]? = some none) :
    (table V).Step (.chain s xs) m out := by
  refine ⟨done.scopes,?_,zero,done.runtime,?_,?_,done.retired⟩
  · exact done.size.trans (Nat.add_assoc _ _ _)
  · exact fun j lt h => done.other j lt (fun owned => h (Binding.owns.mpr owned))
  · exact fun j h => done.expired j (Binding.owns.mp h)

theorem released (cell : Cell m j) :
    (table V).Step (.output id j x) m (Dynamic.released m j) := by
  obtain ⟨b,live,_⟩ := cell.live
  have size := Dynamic.released_size (m := m) (j := j)
  refine ⟨rfl,size,(Dynamic.released_other m (Ne.symm cell.nz)).trans cell.zero,cell.runtime,
    ?_,?_,fun _ lo hi => by rw [size] at hi; omega⟩
  · intro i _ ne
    exact Dynamic.released_other m (fun eq => ne (List.mem_singleton.mpr eq))
  · intro i h
    obtain rfl := List.mem_singleton.mp h
    exact Dynamic.released_at live

theorem discharge (destroy : Destroy p V) : (table V).Destructor p := by
  intro m γ k vs a valid room
  cases a with
  | chain s xs =>
    change m.blocks.size + (2 + xs.length) ≤ 2^31 at room
    refine Rule.consequence (destroy γ m s xs k vs valid (by omega)) .rfl ?_
    intro exit out ev
    iintro %facts
    obtain ⟨rfl,_,done,zero⟩ := facts
    ipureintro
    exact ⟨rfl,gone done zero⟩
  | output id j x =>
    change Cell m j at valid
    obtain ⟨b,live,simple⟩ := valid.live
    refine Rule.lift (out := Dynamic.released m j) (exit := .fall)
      (ScalarExit.destroy simple valid.nz live) ?_
    change iprop(heap γ m ∗ output γ j x ⊢ _)
    unfold output
    iintro ⟨W,O,X⟩
    ihave %proof := owner_agreement $$ [$W $O]
    obtain ⟨b,alloc⟩ := proof
    have retire := retire_array (γ := γ) (xs := [x]) (g := 0) alloc
      (Dynamic.released_at alloc.present) (fun _ => Dynamic.released_other m) valid.runtime
    have scalar : integer γ ⟨j,0⟩ 0 x ⊢ slice γ ⟨j,0⟩ 0 [x] := by
      simp only [slice]
      iintro C
      iframe
    ihave S := scalar $$ X
    imod retire $$ [$W $O $S] with W
    imodintro
    iframe W
    ipureintro
    exact ⟨rfl,released valid⟩

end Theseus.Applications.Lists
