import Theseus.Library.Reverse.ClientCleanup

/-! Layout and declaration of a caller's automatic array followed by a
scalar. Both addresses come from allocation sites. -/
noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

structure Layout where
  id : String
  frame : String
  loc : Position
  init : String
  item : Nat → String
  scalar : String
  read : String

namespace Layout
variable (d : Layout)

def declarations (xs : List Int) (answer : Int) : List Stmt :=
  [Site.statement d.id d.init d.item xs,
   .seq [.decl ⟨d.frame,.int,false⟩ (atom d.scalar answer)]]

def frameRead :=
  Expr.cast ⟨.int,.prvalue,d.read⟩ "LValueToRValue" (.var ⟨.int,.lvalue,d.read⟩ d.frame)

def base (xs : List Int) := (site d.id).after xs

def frameSite (xs : List Int) : Site :=
  ⟨d.frame,(d.base xs).blocks,
    {names := [(d.id,(site d.id).addr)], owned := [home d.id]},[{}]⟩

/-- A single array allocation precedes the scalar, irrespective of extent. -/
def frameBlock := home d.id + 1

def temporary : Block :=
  {storage := .auto, phase := .reserved, localDecl := some d.frame, ty := some .int,
   size := 1, fill := .uninit, cells := ∅}

def scalarBlock (answer : Int) : Block :=
  {d.temporary with phase := .live, cells := d.temporary.cells.insert 0 (.num answer)}

def ready (xs : List Int) (answer : Int) :=
  (d.frameSite xs).install (d.scalarBlock answer)

variable {p : Program} {xs : List Int} {answer : Int} {γ : GName}

theorem frameInit (fits : Fits answer) :
    Exec p (.seq [.decl ⟨d.frame,.int,false⟩ (atom d.scalar answer)])
      (d.base xs) (d.ready xs answer) := by
  intro k vs
  refine Arguments.seq.trans (Arguments.declLit (mid := (d.frameSite xs).install d.temporary)
    (a := (d.frameSite xs).addr) rfl ?_)
  rw [Site.literal_int _ fits]
  rfl

theorem frameIssue :
    heap γ (d.base xs) ⊢ |==> (heap γ (d.ready xs answer) ∗
      owner γ d.frameBlock .auto .int 1 ∗ slice γ ⟨d.frameBlock,0⟩ 0 [answer]) := by
  have nz : d.frameBlock ≠ 0 := Nat.succ_ne_zero _
  refine fresh_array (b := d.scalarBlock answer) (xs := [answer]) rfl ⟨nz,rfl,rfl,rfl,rfl⟩
    ?_ ((d.frameSite xs).old _) rfl
  rintro (_|i) x hx
  · simp at hx
    subst x
    exact ⟨nz,rfl,by change 0 < 1; decide,rfl,rfl,rfl,rfl,trivial,rfl⟩
  · simp at hx

theorem frameView (ne : d.id ≠ d.frame) (pos : 0 < xs.length) :
    Buffer (d.ready xs answer) d.id (home d.id) xs.length := by
  refine ⟨Nat.one_ne_zero,pos,?_,⟨Site.result xs,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  simp [Memory.lookup,ready,Site.install,frameSite,home,Site.addr,show (d.id == d.frame) = false by simp [ne],
    List.lookup,
    Pure.pure,Except.pure]

theorem frameLookup : (d.ready xs answer).lookup d.frame = .ok (.loc ⟨d.frameBlock,0⟩) := by
  simp [Memory.lookup,ready,Site.install,frameBlock,home,Site.addr,frameSite,base,Site.after,
    Pure.pure,Except.pure]

theorem frameScope : Footprint (d.ready xs answer) [d.frameBlock,home d.id] := by
  refine ⟨⟨[(d.frame,(d.frameSite xs).addr), (d.id,(site d.id).addr)],rfl⟩,?_⟩
  intro k c hc
  by_cases last : k = d.frameBlock
  · subst k
    have eq : some (some (d.scalarBlock answer)) = some (some c) := hc
    cases Option.some.inj (Option.some.inj eq)
    exact ⟨by simp,rfl,rfl,rfl,rfl,rfl⟩
  · have before : (d.base xs).blocks[k]? = some (some c) := by
      have diff : k ≠ (d.base xs).blocks.size := last
      simpa [ready,Site.install,frameSite,Array.getElem?_push,diff] using hc
    obtain ⟨old,plain⟩ := Footprint.declared.complete _ _ before
    exact ⟨List.mem_cons_of_mem _ old, plain⟩

end Layout

end Theseus.Library.Reverse.Client
