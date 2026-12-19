import Theseus.Library.Ring.Lifetime
import Theseus.Library.Ring.ClientRules
import Theseus.Library.Queue.ClientArray
import Theseus.Library.Reverse.ClientCleanup

/-! The automatic array and pointer-pair declaration shared by the two
hand clients and the generated examples. No library bodies are imported. -/
noncomputable section
namespace Theseus.Library.Ring
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

/-- An unrelated local or temporary may expire while the ring stays
live. The attached object and the backing range suffice to restore
the pure liveness facts. Ownership still requires all spatial tickets. -/
def Recover (V : View) (A : Attachment) : Prop :=
  ∀ {f : Fresh} {m n}, A.held f m → Range m f.base n → 0 < n → n ≤ 2^32 →
    V.live f.site n m

namespace Client

def loc (file : String) (row col : Nat) := s!"{file}:{row}:{col}"

def arraySite : Automatic.Site := ⟨"d16",({} : Memory).blocks,{},({} : Memory).scopes⟩
def values (n : Nat) := arraySite.install (Automatic.Site.active n ∅)
def fresh (n : Nat) : Fresh :=
  ⟨(values n).blocks,{names := [("d16",arraySite.addr)],owned := [1]},[{}],"d17",arraySite.addr,0⟩

def base (file : String) (n col : Nat) : Expr :=
  let pos := loc file 5 col
  .cast ⟨.ptr .int,.prvalue,pos⟩ "ArrayToPointerDecay" (var pos "d16" (.array .int n))

def past (file : String) (n : Nat) : Expr :=
  .binary ⟨.ptr .int,.prvalue,loc file 5 40⟩ "+" (base file n 40)
    (.lit ⟨.int,.prvalue,loc file 5 47⟩ n)

def array (file : String) (n : Nat) := Automatic.Site.zeros "d16" (loc file 4 17) n

def construct (file : String) (n : Nat) :=
  (fresh n).stmt ⟨.record ringName,.prvalue,loc file 5 26⟩ (base file n 34) (past file n)

def Entry (p : Program) (file : String) (n : Nat) (tail : List Stmt) : Prop :=
  initial p = .live [.exec (.block (array file n :: construct file n :: tail)),
    .endCall "main" .int] [] {}

def rest (tail : List Stmt) : Code :=
  tail.map Instr.exec ++ [.leave,.endCall "main" .int]

structure Context (n : Nat) (m : Memory) : Prop where
  scopes : m.scopes = (fresh n).scheduled :: (fresh n).rest
  covers : ∀ j b, m.blocks[j]? = some (some b) →
    (fresh n).owns j ∨ j = 1 ∧ Reverse.Client.Plain b

variable {p : Program} {V : View} {A : Attachment} {file : String} {n cost : Nat}
  {m out : Memory} {W : Nat → Prop}

theorem Context.receiver (ctx : Context n m) :
    m.lookup "d17" = .ok (.loc (fresh n).site.loc) := by
  simp only [Memory.lookup,ctx.scopes]
  rfl

theorem Context.built (made : (fresh n).Constructed m) : Context n m := by
  refine ⟨made.scopes,?_⟩
  intro j b h
  have bound := (Array.getElem?_eq_some_iff.mp h).choose
  by_cases old : j < (fresh n).bs.size
  · rw [made.prior j old] at h
    change j < 2 at old
    have eq : j = 1 := by
      by_cases z : j = 0
      · subst j; cases h
      · omega
    subst j
    have same : some (some (Automatic.Site.active n ∅)) = some (some b) := h
    cases Option.some.inj (Option.some.inj same)
    exact .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  by_cases hi : (fresh n).bs.size + 7 ≤ j
  · simp [made.params j hi bound] at h
  by_cases tmp : j = (fresh n).bs.size + 1
  · subst j; simp [made.temporary] at h
  left
  unfold Fresh.owns
  omega

theorem Context.after (ctx : Context n m) (step : Changes m out cost W) : Context n out := by
  refine ⟨step.scopes.trans ctx.scopes,?_⟩
  intro j b hb
  by_cases old : j < m.blocks.size
  · have atOld : m.blocks[j]? = some m.blocks[j] := Array.getElem?_eq_some_iff.mpr ⟨old,rfl⟩
    cases eq : m.blocks[j] with
    | none => rw [eq] at atOld; simp [step.dead j atOld] at hb
    | some c =>
      rw [eq] at atOld
      obtain ⟨cells,pres⟩ := step.shape _ _ atOld
      cases Option.some.inj (Option.some.inj (hb.symm.trans pres))
      exact ctx.covers j c atOld
  · have lt := (Array.getElem?_eq_some_iff.mp hb).choose
    simp [step.retired j (Nat.le_of_not_lt old) lt] at hb

theorem range : Range (fresh n).before (fresh n).base n :=
  ⟨Nat.one_ne_zero,⟨Automatic.Site.active n ∅,rfl,rfl,rfl,by change 0+n ≤ n; omega⟩,rfl⟩

theorem direct : Range.direct (fresh n).before (fresh n).base := by
  intro b hb
  have same : some (some (Automatic.Site.active n ∅)) = some (some b) := hb
  cases Option.some.inj (Option.some.inj same)
  rfl

theorem decay (ambient : (fresh n).Ambient m) (pos : 0 < n) (col : Nat) :
    Eval p (base file n col) m (.ptr (fresh n).base) m := by
  have name : m.lookup "d16" = .ok (.loc (fresh n).base) := by
    rw [ambient.lookup "d16" (by change "d16" ≠ "d17"; decide)]
    rfl
  have present : m.blocks[(fresh n).base.block]? = some (some (Automatic.Site.active n ∅)) :=
    ambient.present _ (by change 1 < 2; decide)
  refine Eval.cast (Eval.var name) (by decide) ?_
  change m.address (.loc (fresh n).base) = _
  simp [Memory.address,Memory.element,Memory.storageAt,show (fresh n).base.block ≠ 0 from Nat.one_ne_zero,
    present,show (fresh n).base.index = 0 by rfl,Automatic.Site.active,pos,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem arguments (pos : 0 < n) (size : n ≤ 2^30) :
    (fresh n).Arguments p n (base file n 34) (past file n) := by
  intro m ambient
  refine ⟨decay ambient pos 34,?_⟩
  let a := (fresh n).base
  have present : m.blocks[a.block]? = some (some (Automatic.Site.active n ∅)) :=
    ambient.present _ (by change 1 < 2; decide)
  have r : Range m a n :=
    ⟨Nat.one_ne_zero,⟨_,present,rfl,rfl,by change 0+n ≤ n; omega⟩,ambient.runtime⟩
  have literal : Eval p (.lit ⟨.int,.prvalue,loc file 5 47⟩ n) m (.num n) m := by
    rw [← Automatic.Site.literal_int (loc file 5 47) (show Fits (n : Int) by unfold Fits; omega)]
    exact Eval.lit
  have compute : binaryOp m (.ptr .int) "+" (.ptr a) (.num n) = .ok (m,.ptr (advance a n)) := by
    simp [binaryOp,show isAssign "+" = false by rfl,binaryValue,r.one_past,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  let info : Info := ⟨.ptr .int,.prvalue,loc file 5 40⟩
  refine Eval.both (fun _ _ => rfl) (decay ambient pos 40) literal ?_ ?_
  · intro k vs
    change [applyBinary info "+" false k (.num n :: .ptr a :: vs) m] = _
    simp [applyBinary,operands,info,compute]; rfl
  · intro k vs
    change [applyBinary info "+" true k (.ptr a :: .num n :: vs) m] = _
    simp [applyBinary,operands,info,compute]; rfl

end Client
end Theseus.Library.Ring
