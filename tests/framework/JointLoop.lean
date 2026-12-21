import Theseus.Framework.JointLoop
import Theseus.Framework.Spatial
import Theseus.Framework.WhileMode
import Theseus.Applications.Seek.Selected
import Theseus.Applications.Seek.Borrow
import Theseus.Applications.Seek.CursorOps

/-! Object search, using only the imported iterator dictionary and its
    primitive test. No premise invokes the old traversal or its result. -/
noncomputable section
namespace Theseus.Tests.JointSearch
open Framework Framework.VC Logic Logic.Indexed Library Library.Search
open Applications.Seek Iris Iris.BI
local bi (IProp CppGF)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

abbrev D := Selection.int4.template
abbrev Mark := JointLoop.Cursor Nat Int
abbrev locs := (symbols .int4).locals .object
def method := cpp_select% (definition library (D.fn .object))
def loopPos := cpp_select% (method.position 2)

variable {p : Program} {w : Window D} {m : Memory} {F : Nat → Memory}
  {xs : List Int} {γ : GName} {k : Code} {vs : Stack}

def site (link : Header.Linked library p) : JointLoop.Site p :=
  ⟨method.link link,(LoopSite.ofPosition loopPos).link link,Marked.test D locs .object,
    Marked.loopBody D locs .object,rfl⟩

variable (ops : Operations p w locs .object m F) (P : Assertion)

def model : JointLoop.Model Nat Int Nat where
  empty _ := 2
  decide i x _ := if x = w.key then .stop 3 else .advance 3 1 (i+1)
  value i ys := i + seek w.key ys
  inv z := (Method.padded (F z.state) z.paid).blocks.size + (4*z.rest.length+3) ≤ 2^31
  ready := Suffix w m
  own _ _ := P
  writes _ := False
  retires _ _ := False
  base _ := m
  activation := F
  extent := m.blocks.size
  width := 4
  baseSize _ := rfl
  localSize := ops.size
  prior := ops.prior

theorem agrees (i : Nat) (ys : List Int) :
    (model ops P).cost i ys = tests w.key ys := by
  induction ys generalizing i with
  | nil => rfl
  | cons x ys ih =>
    have choice : (model ops P).decide i x ys =
        (if x = w.key then .stop 3 else .advance 3 1 (i+1)) := rfl
    rw [JointLoop.Model.cost,choice,tests]
    by_cases hit : x = w.key
    · simp only [hit,↓reduceIte]
    · simp only [hit,↓reduceIte,ih]

theorem emptyCost (i : Nat) : (model ops P).cost i [] = 2 := rfl

theorem missCost (i : Nat) (x : Int) (miss : x ≠ w.key) :
    (model ops P).cost i [x] = 6 := by
  rw [agrees]
  simp [tests,miss]

theorem tested {i paid : Nat} {flag : Bool} {u v : Memory}
    (h : Operations.Tested .object w.key (i,xs) u flag v) :
    ((model ops P).turn ⟨i,xs,paid⟩).flag = flag ∧
      v = Method.padded u ((model ops P).turn ⟨i,xs,paid⟩).fee := by
  cases h with
  | empty => exact ⟨rfl,rfl⟩
  | found => simp [JointLoop.Model.turn,model,JointLoop.Decision.flag,JointLoop.Decision.fee,Mode.extra]
  | advance _ _ _ _ miss =>
    simp [JointLoop.Model.turn,model,JointLoop.Decision.flag,JointLoop.Decision.fee,Mode.extra,miss]

theorem shape {z t : Mark} (move : (model ops P).Move z t) :
    ∃ i x ys j, z = ⟨i,x::ys,j⟩ ∧ t = ⟨i+1,ys,j+3+1⟩ ∧ x ≠ w.key := by
  cases move with
  | @step i r x ys j g b selected =>
    change (if x = w.key then JointLoop.Decision.stop 3 else .advance 3 1 (i+1)) =
      .advance g b r at selected
    split at selected
    · cases selected
    · rename_i miss
      cases selected
      exact ⟨_,_,_,_,rfl,rfl,miss⟩

theorem laws (link : Header.Linked library p) :
    (model ops P).Laws γ (site link) := by
  constructor
  · intro z live
    have data : Suffix w m z.state z.rest := live.owns
    exact data.data.runtime
  · exact fun _ _ _ _ _ impossible => impossible.elim
  · rintro ⟨i,ys,j⟩ live
    obtain ⟨flag,v,seen,run⟩ := ops.inspect (i,ys) (Method.padded (F i) j)
      ⟨⟨live.owns,j,rfl⟩,live.holds.1⟩
    obtain ⟨eq,rfl⟩ := tested ops P (paid := j) seen
    rw [← eq] at run
    exact run
  · intro z t live move
    obtain ⟨i,x,ys,j,rfl,rfl,miss⟩ := shape ops P move
    have suffix : Suffix w m i (x::ys) := live.owns
    have room : (Method.padded (F i) j).blocks.size + (4*(x::ys).length+3) ≤ 2^31 :=
      live.holds.1
    obtain ⟨_,step⟩ := ops.increment i (j+3) suffix.more (by
      simp only [Method.padded_size,Mode.extra,List.length_cons] at room ⊢
      omega)
    have fee : ((model ops P).turn ⟨i,x::ys,j⟩).fee = 3 := by
      simp [JointLoop.Model.turn,model,JointLoop.Decision.fee,miss]
    rw [JointLoop.Model.tested,JointLoop.Model.store,fee,Method.padded_add]
    exact Guard.inBlock step
  · intro z t live move
    obtain ⟨i,x,ys,j,rfl,rfl,_⟩ := shape ops P move
    have room : (Method.padded (F i) j).blocks.size + (4*(x::ys).length+3) ≤ 2^31 :=
      live.holds.1
    change (Method.padded (F (i+1)) (j+3+1)).blocks.size + (4*ys.length+3) ≤ 2^31
    simp only [List.length_cons,Method.padded_size,ops.size] at room ⊢
    omega
  · intro z t live move
    obtain ⟨i,x,ys,j,rfl,rfl,_⟩ := shape ops P move
    exact (show Suffix w m i (x::ys) from live.owns).advance
  · intro z t _ move
    obtain ⟨i,x,ys,j,rfl,rfl,miss⟩ := shape ops P move
    change i+1 + seek w.key ys = i + seek w.key (x::ys)
    simp only [seek,miss,↓reduceIte]
    omega
  · intro z t _ _
    refine ⟨rfl,?_,fun _ _ _ impossible => impossible.elim,fun _ h => h,
      fun _ _ _ _ => rfl,fun _ _ => rfl⟩
    change heap γ m ∗ P ⊢ |==> (heap γ m ∗ P)
    iintro H
    imodintro
    iexact H

theorem stopNonempty (link : Header.Linked library p) (i count : Nat)
    (live : (model ops P).Live ⟨i,w.key::xs,count⟩) :
    let z : Mark := ⟨i,w.key::xs,count⟩
    let M := model ops P
    0 < z.rest.length ∧ M.Stop γ (site link) z (M.store z) (M.tested z) ∧
      (M.tested z).blocks.size = (M.store z).blocks.size + 3 ∧
      (M.tested z).blocks.size ≠ (M.store z).blocks.size + 4 := by
  intro z M
  have no : (M.turn z).flag = false := by
    simp [M,z,model,JointLoop.Model.turn,JointLoop.Decision.flag]
  have seen : M.plan.Seen z (M.store z) false (M.tested z) := ⟨live,no,rfl⟩
  have stop := (laws (γ := γ) ops P link).stop seen
  have fee : M.slots z = 3 := by
    change (model ops P).cost i (w.key::xs) = 3
    rw [agrees]
    simp [tests]
  have paid : (M.tested z).blocks.size = (M.store z).blocks.size + M.slots z := stop.paid
  exact ⟨Nat.succ_pos _,stop,by omega,by omega⟩

def first (w : Window D) (xs : List Int) : Mark := ⟨w.first,xs,0⟩

theorem start (data : Suffix w m w.first xs) (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31) :
    (model ops P).Live (first w xs) := by
  refine ⟨⟨?_,rfl⟩,data,?_⟩
  · change (F w.first).blocks.size + (4*xs.length+3) ≤ 2^31
    rw [ops.size,Nat.add_assoc]
    exact space
  · change (F w.first).blocks.size + (model ops P).cost w.first xs ≤ 2^31
    rw [agrees,ops.size,Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (tests_bound w.key xs) _) _) space

theorem last {z : Mark} (no : ((model ops P).turn z).flag = false) :
    (model ops P).answer z = z.state := by
  rcases z with ⟨i,ys,j⟩
  rcases ys with _|⟨x,ys⟩
  · rfl
  · by_cases hit : x = w.key
    · change i + seek w.key (x::ys) = i
      simp [seek,hit]
    · simp [JointLoop.Model.turn,model,JointLoop.Decision.flag,hit] at no

theorem leave (link : Header.Linked library p) (z : Mark)
    (finish : (model ops P).Finished γ (site link) (first w xs) z
      ((model ops P).answer (first w xs))) :
    To p (.live (tail D locs .object k) vs ((model ops P).tested z))
      (resume k vs (.value (.num ((model ops P).answer z))) ((model ops P).returned z)) := by
  have data : Suffix w m z.state z.rest := finish.stop.seen.owns
  rw [last ops P finish.stop.seen.checked.1]
  let paid := z.paid + ((model ops P).turn z).fee
  rw [JointLoop.Model.tested,JointLoop.Model.store,Method.padded_add]
  have read := return_value (ops.bound z.state).pad
    (ops.inputs (count := paid) data) (ops.read z.state paid) (k := k) (vs := vs)
  exact read.trans ((ops.leave _ _ _ _).trans finish_call)

/-- Whole imported object-mode invocation, including dispatch, setup,
    return, caller history, the complete loan and any external frame. -/
theorem invoke (link : Header.Linked library p) (inputs : Inputs w m)
    (length : w.first + xs.length = w.last) (phase : Object.Ordinary k)
    (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31) :
    Invocation γ p (D.fn .object) [.loc w.base,.loc w.range] m (values γ w w.first xs) k vs
      (retained m (Mode.slots .object w.key xs) (.num (result w xs)) [] (values γ w w.first xs)) := by
  intro info order stack gathered
  apply Rule.inspect (suffix inputs length)
  intro data
  have checked := originalAt (instantiated link .int4)
  have fresh := checked.shape.locals .object
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space
    omega
  let ops := Objects.dictionary checked Selection.int4.layout inputs fresh room
  let P := values γ w w.first xs
  have enter := (launch (i := info) (k := k) inputs fresh (checked.search .object) gathered).trans
    (ops.start k vs)
  have path := (laws (γ := γ) ops P link).rule (start ops P data space)
    (exit := fun i => .value (.num i)) (tail := tail D locs .object k)
    (entryWord := []) (returnWord := []) (k := k) (vs := vs) phase enter
    (leave ops P link)
  apply Rule.consequence path (.rfl)
  intro e out word
  apply exists_elim
  intro z
  apply Take.pureLeft
  rintro ⟨done,rfl,rfl,rfl⟩
  have count : (model ops P).finalCount z = Mode.slots .object w.key xs := by
    rw [done.count]
    change 4 + (0 + (model ops P).cost w.first xs) = _
    rw [Nat.zero_add,agrees ops P w.first xs]
    rfl
  rw [JointLoop.Model.returned,count]
  unfold retained
  exact sep_intro_emp_valid_left (pure_intro ⟨rfl,rfl,rfl⟩) .rfl

#print axioms agrees
#print axioms stopNonempty
#print axioms laws
#print axioms invoke
end Theseus.Tests.JointSearch
