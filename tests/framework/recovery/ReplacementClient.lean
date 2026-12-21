import ReplacementSpan
import ReplacementExit
import Theseus.Applications.OwnerInput
import Theseus.Applications.OwnerRegistration

/-! Open client. The interface supplies ownership rules. The translation
    unit, executable witness and private representation enter later. -/
noncomputable section
namespace Theseus.Tests.Replacement
open Logic Library Library.Unique Framework.Automatic Applications.Owning Iris Iris.BI
local bi (IProp CppGF)
set_option maxHeartbeats 600000

abbrev f := secondFile
def a : Site := ⟨f.a,1,2⟩
def b : Site := ⟨f.b,4,6⟩
def c : Site := ⟨f.c,24,27⟩

def ready (x y : Int) : List Item := [⟨b,some (15,y)⟩,⟨a,some (5,x)⟩]
def moved (y : Int) : List Item := [⟨b,none⟩,⟨a,some (15,y)⟩]
def owners (y : Int) (other : Holding) : List Item :=
  [⟨c,some (15,y)⟩,⟨b,other⟩,⟨a,none⟩]

def before (x y : Int) :=
  [Caller.decl f.a (f.atPos 5 15) emptyName [],f.make 6 15 f.b x,
   f.assign 7 f.a f.b,f.check 8 9 f.b 1,f.reset 9 f.b (some y)]
def changeOwner := [f.assign 10 f.a f.b]
def handOff := [f.assign 11 f.a f.a,f.take 12 f.c f.a,f.check 13 9 f.a 2]
def again (z : Int) := [f.reset 14 f.b (some z)]
def releaseLast := [f.reset 15 f.b none]

def Live (m : Memory) (j : Nat) (x : Int) :=
  Target m (some j) ∧ m.load (.loc ⟨j,0⟩) = .ok (.num x)

def Committed (y : Int) (m : Memory) := m.blocks[5]? = some none ∧ Live m 15 y
def Prepared (y : Int) (m : Memory) := Committed y m ∧ m.blocks[31]? = some none ∧
  m.actions = [(dtorName,.loc c.loc),(dtorName,.loc b.loc),(dtorName,.loc a.loc)]

variable {p : Program} {V : View} {xs zs : List Item} {rest : List Scope} {γ : GName}
  {x y z : Int} {n j : Nat} {m : Memory} {s : Site}

theorem readAt (h : Frame (interface V) xs rest n m)
    (cut : Focus s.id ⟨s,some (j,x)⟩ ⟨s,some (j,x)⟩ xs zs zs xs) :
    Indexed.heap γ m ∗ (interface V).resources γ xs ⊢ ⌜Live m j x⌝ := by
  iintro H
  ihave %read := borrow cut h $$ H
  ipureintro
  exact ⟨(valid h cut.before).2,read.2⟩

theorem prepare (spec : Spec p V) (fx : Fits x) (fy : Fits y) :
    Span (interface V) p [] 1 (before x y) (ready x y) 18
      (fun m => Live m 5 x ∧ Live m 15 y) := by
  refine Span.cons (by cpp_automatic_run) ?_
  refine Span.cons (by cpp_automatic_run) ?_
  refine Span.cons (by cpp_automatic_run) ?_
  refine Span.cons (guardFalse (by cpp_automatic_run)) ?_
  refine Span.cons (by cpp_automatic_run) ?_
  apply Span.inspect
  intro m rest γ h
  iintro H
  ihave %old := readAt (s := a) (j := 5) (x := x) h (by cpp_edit_slot) $$ H
  ihave %new := readAt (s := b) (j := 15) (x := y) h (by cpp_edit_slot) $$ H
  ipureintro
  exact ⟨old,new⟩

theorem replace (spec : Spec p V) :
    Span (interface V) p (ready x y) 18 changeOwner (moved y) 23 (Committed y) := by
  refine Span.cons (by cpp_automatic_run) ?_
  apply Span.inspect
  intro m rest γ h
  iintro H
  ihave %survivor := readAt (s := a) (j := 15) (x := y) h (by cpp_edit_slot) $$ H
  ipureintro
  exact ⟨gone h (by decide) (by
    simp [Ledger.owns,interface,Item.owns,Site.ownsBlock,a,b,targetOf]),survivor⟩

theorem readopt (spec : Spec p V) :
    Span (interface V) p (moved y) 23 handOff (owners y none) 31 (Committed y) := by
  refine Span.cons (by cpp_automatic_run) ?_
  refine Span.cons (by cpp_automatic_run) ?_
  refine Span.cons (guardFalse (by cpp_automatic_run)) ?_
  apply Span.inspect
  intro m rest γ h
  iintro H
  ihave %survivor := readAt (s := c) (j := 15) (x := y) h (by cpp_edit_slot) $$ H
  ipureintro
  exact ⟨gone h (by decide) (by
    simp [Ledger.owns,interface,Item.owns,Site.ownsBlock,a,b,targetOf]),survivor⟩

theorem acquire (spec : Spec p V) (fz : Fits z) :
    Span (interface V) p (owners y none) 31 (again z) (owners y (some (31,z))) 34
      (fun m => Live m 15 y ∧ Live m 31 z) := by
  refine Span.cons (by cpp_automatic_run) ?_
  apply Span.inspect
  intro m rest γ h
  iintro H
  ihave %preserved := readAt (s := c) (j := 15) (x := y) h (by cpp_edit_slot) $$ H
  ihave %third := readAt (s := b) (j := 31) (x := z) h (by cpp_edit_slot) $$ H
  ipureintro
  exact ⟨preserved,third⟩

theorem clear (spec : Spec p V) :
    Span (interface V) p (owners y (some (31,z))) 34 releaseLast (owners y none) 36
      (Prepared y) := by
  refine Span.cons (by cpp_automatic_run) ?_
  apply Span.inspect
  intro m rest γ h
  iintro H
  ihave %survivor := readAt (s := c) (j := 15) (x := y) h (by cpp_edit_slot) $$ H
  ipureintro
  refine ⟨⟨gone h (by decide) ?_,survivor⟩,gone h (by decide) ?_,View.actions h.live h.scopes⟩ <;>
    simp [Ledger.owns,interface,Item.owns,Site.ownsBlock,a,b,c,targetOf]

#print axioms readAt
#print axioms prepare
#print axioms replace
#print axioms readopt
#print axioms acquire
#print axioms clear
end Theseus.Tests.Replacement
