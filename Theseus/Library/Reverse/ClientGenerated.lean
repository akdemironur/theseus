import Theseus.Library.Reverse.ClientCleanup

/-! Generated programs may reverse a framed subrange once or twice, then
read any in-range cell. Positions and all values, lengths and offsets are
parameters. Instantiation only proves input facts and source identity. -/

noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

def expected (left xs right : List Int) (twice : Bool) :=
  left ++ (if twice then xs else xs.reverse) ++ right

def generatedMain (id fn : String) (l : Position) (left xs right : List Int)
    (twice : Bool) (i : Nat) : List Stmt :=
  let all := left ++ xs ++ right
  let invokeAt := fun row => call id fn l row all.length left.length xs.length
  let ret := fun row => Stmt.ret (some (read id (l row 10) (l row 12) all.length i))
  Site.statement id (l 13 14) (fun j => l 13 (15+5*j)) all :: invokeAt 14 ::
    (if twice then [invokeAt 15, ret 16] else [ret 15])

variable {p : Program} {id fn : String} {l : Position}
  {left xs right : List Int} {twice : Bool} {i n : Nat} {answer : Int}
  {m : Memory} {γ : GName} {loc idx : String}

theorem returnCell (view : Buffer m id (home id) n) (scope : Footprint m [home id])
    (size : xs.length = n) (fit : n ≤ 2147483647) (atIndex : xs[i]? = some answer) :
    heap γ m ∗ slice γ ⟨home id,0⟩ 0 xs ∗ owner γ (home id) .auto .int n ⊢
    wp p (.live (code [.ret (some (read id loc idx n i))]) [] m) [] (result answer) := by
  refine inspect atIndex ?_
  intro _ h
  have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
  have val := view.eval_read (p := p) (pos := loc) (idx := idx) (by omega) h
  refine BIBase.Entails.trans ?_ (finish (γ := γ) (objects := [(home id,xs)]) scope val)
  simp only [issued,size]
  iintro ⟨W,X,O⟩
  iframe

theorem generated (spec : Spec p fn)
    (entry : initial p = .live
      [.exec (.block (generatedMain id fn l left xs right twice i)), .endCall "main" .int] [] {})
    (positive : 0 < (left ++ xs ++ right).length)
    (fit : (left ++ xs ++ right).length ≤ 2147483647)
    (room : 2 + 2 * cost xs.length ≤ 2^31)
    (values : ∀ z ∈ (left ++ xs ++ right), Fits z)
    (atIndex : (expected left xs right twice)[i]? = some answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  let all := left ++ xs ++ right
  let ss := (generatedMain id fn l left xs right twice i).tail
  refine start (xs := all) (ss := ss) entry (by unfold all; omega) positive values ?_
  intro γ
  have view := declared (id := id) positive
  have scope := Footprint.declared (id := id) (xs := all)
  have space : ((site id).after all).blocks.size + cost xs.length ≤ 2^31 := by
    change 2 + cost xs.length ≤ 2^31
    omega
  refine BIBase.Entails.trans (Q := iprop(heap γ ((site id).after all) ∗
    slice γ ⟨home id,0⟩ 0 all ∗ owner γ (home id) .auto .int all.length)) ?_ ?_
  · iintro ⟨W,O,H⟩; iframe
  refine invoke (left := left) (xs := xs) (right := right) spec view rfl fit space ?_
  intro mid first
  have midView := view.restored first
  have midScope := scope.restored first ⟨Site.result all, (site id).present _⟩
  have size : (left ++ xs.reverse ++ right).length = all.length := by simp [all]
  cases twice with
  | false => exact returnCell midView midScope size fit atIndex
  | true =>
    have nextRoom : mid.blocks.size + cost xs.reverse.length ≤ 2^31 := by
      rw [first.size,List.length_reverse]
      change 2 + cost xs.length + cost xs.length ≤ 2^31
      omega
    have again := invoke (left := left) (xs := xs.reverse) (right := right)
      (γ := γ) (g := 0) (l := l) (row := 15) (vs := []) (post := result answer)
      (R := owner γ (home id) .auto .int all.length)
      (k := code [.ret (some (read id (l 16 10) (l 16 12) all.length i))])
      spec midView size fit nextRoom
    rw [List.length_reverse] at again
    refine again ?_
    intro out second
    obtain ⟨b,hb,_⟩ := midView.block
    have finalScope := midScope.restored second ⟨b,hb⟩
    rw [List.reverse_reverse]
    exact returnCell (midView.restored second) finalScope rfl fit atIndex

end Theseus.Library.Reverse.Client
