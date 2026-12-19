import Theseus.Library.Reverse.ClientAccess
import Theseus.Logic.ArrayOwnership
import Theseus.Logic.ReturnRules

/-! Framing a prefix, suffix and arbitrary caller resource around an
open reverse call. The only callee assumption is `Reverse.Spec`. -/

noncomputable section
namespace Theseus.Library.Reverse.Client
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {id fn : String} {j n g row : Nat}
  {l : Position} {γ : GName} {k : Code} {vs : Stack} {post : Post} {R : Assertion}
  {left xs right : List Int}

/-- A reverse call through any expression designating the borrowed
subrange. Both ends and the arbitrary frame survive the open call. -/
theorem invoke_expr {i : Info} {arg len : Expr} (spec : Spec p fn)
    (base : Eval p arg m (.ptr ⟨j,left.length⟩) m)
    (count : Eval p len m (.num xs.length) m)
    (r : Range m ⟨j,left.length⟩ xs.length) (fits : xs.length ≤ 2147483647)
    (room : m.blocks.size + cost xs.length ≤ 2^31)
    (next : ∀ out, Restored m out ⟨j,left.length⟩ xs.length →
      iprop(heap γ out ∗ slice γ ⟨j,0⟩ g (left ++ xs.reverse ++ right) ∗ R ⊢
        wp p (.live k vs out) [] post)) :
    heap γ m ∗ slice γ ⟨j,0⟩ g (left ++ xs ++ right) ∗ R ⊢
      wp p (.live (.exec (.eval (.call i fn [arg,len])) :: k) vs m) [] post := by
  have run := spec γ m ⟨j,left.length⟩ g xs i arg len base count r fits room (.drop :: k) vs
  have first : To p (.live (.exec (.eval (.call i fn [arg,len])) :: k) vs m)
      (.live (.eval (.call i fn [arg,len]) :: .drop :: k) vs m) := Segment.one rfl rfl
  apply first.wp
  have start : advance ⟨j,0⟩ left.length = ⟨j,left.length⟩ := by simp [advance]
  have split := slice.split (γ := γ) (a := ⟨j,0⟩) (g := g) left (xs ++ right)
  have join := slice.join (γ := γ) (a := ⟨j,0⟩) (g := g) left (xs.reverse ++ right)
  have inner := slice.join (γ := γ) (a := ⟨j,left.length⟩) (g := g) xs.reverse right
  rw [start] at split join
  rw [List.length_reverse] at inner
  let frame := iprop(slice γ ⟨j,0⟩ g left ∗
    slice γ (advance ⟨j,left.length⟩ xs.length) g right ∗ R)
  have framed := run.frame frame
  refine BIBase.Entails.trans ?_ (Rule.use framed ?_)
  · rw [List.append_assoc]
    iintro ⟨W,H,F⟩
    ihave ⟨A,B⟩ := split $$ H
    ihave ⟨X,C⟩ := slice.split xs right $$ B
    unfold frame
    iframe
  · intro e out ev
    unfold frame
    iintro ⟨W,⟨%ok,X⟩,A,C,F⟩
    obtain ⟨rfl,rfl,r⟩ := ok
    have drop : To p (.live (.drop :: k) (.unit :: vs) out) (.live k vs out) :=
      Segment.one rfl rfl
    ihave B := inner $$ [$X $C]
    ihave H := join $$ [$A $B]
    have resumeNext := next out r
    rw [List.append_assoc] at resumeNext
    simp only [resume, List.append_nil]
    iapply drop.wp resumeNext $$ [$W $H $F]

/-- The pointer subexpression may designate one past the end for an
empty slice. The length checks here are on the two literals in the caller. -/
theorem invoke (spec : Spec p fn) (view : Buffer m id j n)
    (size : (left ++ xs ++ right).length = n) (fits : n ≤ 2147483647)
    (room : m.blocks.size + cost xs.length ≤ 2^31)
    (next : ∀ out, Restored m out ⟨j,left.length⟩ xs.length →
      iprop(heap γ out ∗ slice γ ⟨j,0⟩ g (left ++ xs.reverse ++ right) ∗ R ⊢
        wp p (.live k vs out) [] post)) :
    heap γ m ∗ slice γ ⟨j,0⟩ g (left ++ xs ++ right) ∗ R ⊢
      wp p (.live (.exec (call id fn l row n left.length xs.length) :: k) vs m) [] post := by
  simp only [List.length_append] at size
  exact invoke_expr spec (view.eval_offset (by omega) (by omega))
    (eval_atom (by unfold Fits; omega)) (view.range (by omega)) (by omega) room next

def site (id : String) : Site := ⟨id, ({} : Memory).blocks, {}, ({} : Memory).scopes⟩

/-- The array address is determined by the reservation site. -/
def home (id : String) := (site id).blocks.size

def code (ss : List Stmt) : Code := ss.map Instr.exec ++ [.leave,.endCall "main" .int]

def result (answer : Int) := results (· = answer) (fun _ => False)

theorem declared (positive : 0 < xs.length) :
    Buffer ((site id).after xs) id (home id) xs.length := by
  exact ⟨Nat.one_ne_zero,positive,by simp [Memory.lookup,Site.after,Site.install,site,Site.addr,home,Pure.pure,Except.pure],
    ⟨Site.result xs,(site id).present _,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem start {ss : List Stmt} {answer : Int} {loc : String} {pos : Nat → String}
    (entry : initial p = .live
      [.exec (.block (Site.statement id loc pos xs :: ss)), .endCall "main" .int] [] {})
    (size : xs.length < 2^32) (positive : 0 < xs.length) (fits : ∀ z ∈ xs, Fits z)
    (next : ∀ γ, iprop(heap γ ((site id).after xs) ∗ owner γ (home id) .auto .int xs.length ∗
      slice γ ⟨home id,0⟩ 0 xs ⊢ wp p (.live (code ss) [] ((site id).after xs)) [] (result answer))) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  rw [entry]
  apply To.wp Arguments.block
  have nz : (site id).blocks.size ≠ 0 := Nat.one_ne_zero
  have init := Site.execute (p := p) (loc := loc) (pos := pos) nz (by change 1 < 2^31; decide)
    size positive fits (code ss) []
  apply To.wp init
  have enter : heap γ {} ⊢ heap γ (site id).before :=
    heap.transport (fun _ _ h => h) rfl
  have issue := fresh_array (γ := γ) (m := (site id).before) (by rfl)
    (Site.allocation nz xs) (fun _ _ h => Site.slot nz rfl h)
    ((site id).old _) rfl
  rw [show (site id).blocks.size = home id by rfl] at issue
  refine BIBase.Entails.trans (BIBase.Entails.trans of_scalar enter) ?_
  refine BIBase.Entails.trans ?_ wp_update
  iintro W
  imod issue $$ W with H
  imodintro
  unfold result at next
  iapply next γ $$ H

/-- Load from the whole recombined slice, without consuming a borrow. -/
theorem inspect {x : Int} {i : Nat} {s : State} (atIndex : xs[i]? = some x)
    (next : ∀ b, Slot m ⟨j,i⟩ b g .int .live (.num x) →
      iprop(heap γ m ∗ slice γ ⟨j,0⟩ g xs ∗ R ⊢ wp p s [] post)) :
    heap γ m ∗ slice γ ⟨j,0⟩ g xs ∗ R ⊢ wp p s [] post := by
  have load := slice.lookup (γ := γ) (a := ⟨j,0⟩) (m := m) (g := g) atIndex
  simp only [advance,Nat.zero_add] at load
  iintro ⟨W,H,F⟩
  ihave %slot := load $$ [$W $H]
  obtain ⟨b,h⟩ := slot
  iapply next b h $$ [$W $H $F]

end Theseus.Library.Reverse.Client
