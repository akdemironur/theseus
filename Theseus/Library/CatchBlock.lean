import Theseus.Library.Catch
import Theseus.Library.Added

/-! A by-value integer handler may observe arbitrary prior objects. The
handler can call observers that retire private temporary blocks. Its own
parameter is independent of the thrown object and is retired first. -/
noncomputable section
namespace Theseus.Library.Catch
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.Rollback Iris Iris.BI
local bi (IProp CppGF)

def arm (id : String) (ss : List Stmt) : Handlers :=
  [(some ⟨id,.int,false⟩,.block ss)]

def param (x : Int) : Block := {errorBlock x with storage := .auto}
def active (m out : Memory) (id : String) (x : Int) := (caught ⟨out.blocks,m.scopes⟩ id x).enter
def done (m out final : Memory) := released ⟨final.blocks,m.scopes⟩ out.blocks.size
def cleaned (m out final : Memory) (j : Nat) := released (done m out final) j
def localRights (γ : GName) (a : Nat) (x : Int) :=
  iprop(owner γ a .auto .int 1 ∗ slice γ ⟨a,0⟩ 0 [x])
def finish (j : Nat) (k : Code) := Instr.leave :: .leave :: .endCatch (object j) :: k

variable {p : Program} {m out final : Memory} {j n d : Nat} {x : Int} {id key : String}
  {k rest : Code} {stack vs : Stack} {ss : List Stmt} {γ : GName}

theorem enter (scope : out.scopes = m.enter.scopes)
    (present : out.blocks[j]? = some (some (errorBlock x)))
    (nz : j ≠ 0) (space : out.blocks.size < 2^31)
    (whereTo : nextUnwind (object j) rest = .cleanup [.leave] (.handler (arm id ss) vs :: k)) :
    To p (.live (.propagate (object j) :: rest) stack out)
      (.live (ss.map Instr.exec ++ finish j k) vs (active m out id x)) := by
  let old : Memory := ⟨out.blocks,m.scopes⟩
  have empty : out.actions = [] := by simp only [Memory.actions,scope,Memory.enter];rfl
  have leave : out.leave = old := by simp only [Memory.leave,scope,Memory.enter];rfl
  have load : old.load (object j).loc = .ok (.num x) := by
    simp [old,Memory.load,object,Memory.element,Memory.storageAt,present,Memory.accessFault,
      Memory.cellPhase,errorBlock,nz]
  refine (Arguments.propagate whereTo empty).trans ?_
  rw [leave]
  exact (Arguments.catchInt rfl load (bind space)).trans Arguments.block

theorem kept (lt : j < out.blocks.size) : (active m out id x).blocks[j]? = out.blocks[j]? := by
  simp [active,caught,Memory.enter,Array.getElem?_push,Nat.ne_of_lt lt]

@[simp] theorem size : (active m out id x).blocks.size = out.blocks.size+1 := by
  simp [active,caught,Memory.enter]

theorem lookup (ne : key ≠ id) : (active m out id x).lookup key = m.lookup key := by
  simp [active,caught,Memory.enter,Memory.lookup,List.findSome?,List.lookup,beq_eq_false_iff_ne.mpr ne]

theorem runtime (rt : m.constantFloor = none) : (active m out id x).constantFloor = none := rt

theorem parameter (nz : out.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    (active m out id x).lookup id = .ok (.loc ⟨out.blocks.size,0⟩) ∧
    Slot (active m out id x) ⟨out.blocks.size,0⟩ (param x) 0 .int .live (.num x) := by
  refine ⟨?_,nz,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,runtime rt⟩
  · simp [active,caught,Memory.enter,Memory.lookup,List.findSome?,List.lookup,Pure.pure,Except.pure]
  · simp [active,caught,Memory.enter,param]

theorem ticket (nz : out.blocks.size ≠ 0) (rt : m.constantFloor = none) :
    heap γ out ⊢ |==> (heap γ (active m out id x) ∗ localRights γ out.blocks.size x) := by
  have slot := (parameter (id := id) (x := x) nz rt).2
  refine fresh_array (xs := [x]) (by simp) ⟨nz,slot.present,rfl,rfl,rfl⟩ ?_ ?_ (runtime rt)
  · rintro (_|i) y h
    · simp at h; subst y; exact slot
    · simp at h
  · intro l b hb
    exact (kept (Array.getElem?_eq_some_iff.mp hb).choose).trans hb

theorem done_other (ne : j ≠ out.blocks.size) :
    (done m out final).blocks[j]? = final.blocks[j]? := released_other _ ne

theorem done_at (step : Changes (active m out id x) final n (fun _ => False)) :
    (done m out final).blocks[out.blocks.size]? = some none := by
  have lt : out.blocks.size < final.blocks.size := by rw [step.size,size];omega
  simp [done,released,lt]

theorem done_error (present : out.blocks[j]? = some (some (errorBlock x)))
    (step : Changes (active m out id x) final n (fun _ => False)) :
    (done m out final).blocks[j]? = some (some (errorBlock x)) := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  exact (done_other (Nat.ne_of_lt lt)).trans ((step.same j (by rw [size];omega) _root_.id).trans
    ((kept lt).trans present))

theorem consume (nz : j ≠ 0) (rt : m.constantFloor = none)
    (present : out.blocks[j]? = some (some (errorBlock x)))
    (step : Changes (active m out id x) final n (fun _ => False)) :
    heap γ final ∗ localRights γ out.blocks.size x ∗ rights γ j x ⊢ |==> heap γ (cleaned m out final j) := by
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have name : Allocation final out.blocks.size (param x) .auto .int 1 :=
    ⟨by omega,(step.same _ (by rw [size];omega) _root_.id).trans
      (parameter (id := id) (x := x) (out := out) (by omega) rt).2.present,rfl,rfl,rfl⟩
  have thrown : Allocation (done m out final) j (errorBlock x) .exception .int 1 :=
    ⟨nz,done_error present step,rfl,rfl,rfl⟩
  unfold localRights rights cleaned
  iintro ⟨W,C,E⟩
  imod retire_array (γ := γ) (xs := [x]) (g := 0) name (done_at step)
    (fun _ ne => done_other ne) rt $$ [$W $C] with W
  iapply retire_array (xs := [x]) (g := 0) thrown (released_at thrown.present)
    (fun _ ne => released_other _ ne) rt $$ [$W $E]

theorem exit (present : out.blocks[j]? = some (some (errorBlock x)))
    (step : Changes (active m out id x) final n (fun _ => False))
    (free : held (object j) k = false) :
    To p (.live (finish j k) vs final) (.live k vs (cleaned m out final j)) := by
  have empty : final.actions = [] := by
    simp only [Memory.actions,step.scopes,active,Memory.enter];rfl
  have body : final.leave.actions = [] := by
    simp [Memory.actions,Memory.leave,step.scopes,active,caught,Memory.enter,Memory.interleaveExits]
  have last : final.blocks[out.blocks.size]? = some (some (param x)) :=
    (step.same _ (by rw [size];omega) _root_.id).trans
      (by simp [active,Memory.enter,caught,param])
  have closed : final.leave.leave = done m out final := by
    let previous : Memory := ⟨final.blocks,m.scopes⟩
    have plain : Dynamic.Plain (param x) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have eq : final.leave.leave = previous.expire out.blocks.size := by
      simp only [Memory.leave,step.scopes,active,caught,Memory.enter]
      change Method.release previous out.blocks.size = _
      simp [Method.release,show previous.blocks[out.blocks.size]? = _ from last,param,errorBlock]
    rw [eq,plain.expire (m := previous) last]
    rfl
  refine (Arguments.leave empty).trans ((Arguments.leave body).trans ?_)
  rw [closed]
  have live := done_error present step
  have plain : Dynamic.Plain (errorBlock x) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine Segment.one ?_ rfl
  change [releaseException (object j) k vs (done m out final)] = _
  rw [releaseException,free]
  simp [cleaned,exceptionDtor,object,live,Memory.endException,plain.expire live,
    show (Storage.exception == Storage.exception) = true by rfl,
    show (errorBlock x).storage = .exception from rfl,show (errorBlock x).destructor = none from rfl,
    Bind.bind,Option.bind]

theorem balance {W : Nat → Prop} (extend : Added m.enter out d W (Eq j))
    (fresh : m.blocks.size ≤ j) (present : out.blocks[j]? = some (some (errorBlock x)))
    (step : Changes (active m out id x) final n (fun _ => False)) :
    Added m (cleaned m out final j) (d+1+n) W (fun _ => False) := by
  have distinct := (Array.getElem?_eq_some_iff.mp present).choose
  have start : out.blocks.size = m.blocks.size+d := extend.size
  have total := step.size
  rw [size] at total
  have keep (a : Nat) (lt : a < out.blocks.size) (ne : a ≠ j) :
      (cleaned m out final j).blocks[a]? = out.blocks[a]? :=
    (released_other _ ne).trans ((done_other (Nat.ne_of_lt lt)).trans
      ((step.same a (by rw [size];omega) _root_.id).trans (kept lt)))
  refine ⟨rfl,by simp only [cleaned,done,released_size]; omega,?_,?_,?_⟩
  · intro a dead
    have lt := (Array.getElem?_eq_some_iff.mp dead).choose
    exact (keep a (by omega) (by omega)).trans (extend.dead a dead)
  · intro a lt no
    exact (keep a (by omega) (by omega)).trans (extend.same a lt no)
  · intro a lo hi _
    by_cases hit : a = j
    · subst a; exact released_at (done_error present step)
    rcases Nat.lt_or_ge a out.blocks.size with lt|ge
    · exact (keep a lt hit).trans (extend.holes a lo lt (Ne.symm hit))
    refine (released_other _ hit).trans ?_
    rcases Nat.eq_or_lt_of_le ge with eq|gt
    · subst a; exact done_at step
    simp only [cleaned,done,released_size] at hi
    exact (done_other (Nat.ne_of_gt gt)).trans (step.retired a (by rw [size]; omega) hi)

end Theseus.Library.Catch
