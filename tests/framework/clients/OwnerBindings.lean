import OwnerClient
import OwnerProvider
import AB
import BA
import ClientTransferB
import ClientRecoverB
import ClientAB
import ClientBA

/-! Concrete realizations. Rebind both the method parameter and the
    pointer field when A precedes B. The open consumer cannot see these
    IDs, either layout, the checked provider, or any executable here. -/
noncomputable section
namespace Owner.Native
open Theseus Theseus.Framework Theseus.Logic Theseus.Library Theseus.Logic.Indexed
open Iris Iris.BI Owner.Client Owner.Provider
local bi (IProp CppGF)

variable {p h : Program} {a : Move.Ids}

theorem laws (f : String) : Laws (Move.view f) := by
  refine ⟨?_,fun h => Move.Support.target h,fun h same => Move.Support.keep h same⟩
  intro m s q sup
  change Move.Support f m s q at sup
  simp [Memory.address,Memory.element,Memory.storageAt,Unique.Site.loc,sup.nz,sup.header,
    OneField.Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

def shifted := cpp_select% (select Pair.ab_declarations (.method "OwnerCell" "transfer_to")
  (some "bool (OwnerCell &) noexcept"))
def ptr := cpp_select% (field Pair.ab_declarations "OwnerCell" "ptr")
def abIds : Move.Ids := ⟨ptr.field.id,(shifted.fn.params[1]?.get (by rfl)).id⟩

theorem positions :
    Pair.ab.funcs[17]? = some shifted.fn ∧ shifted.fn = abIds.fn ∧
    Pair.ab.records[3]? = some ptr.layout.record ∧ ptr.layout.record = abIds.layout ∧
    abIds.field = "d33" ∧ abIds.arg = "d34" ∧
    Pair.ba.funcs[3]? = some Move.selected.fn ∧
    Pair.ba.records[0]? = some Move.localIds.layout ∧
    (Occurrence.Node.stmt shifted.fn.body).atPath [0,1] = some (.stmt abIds.assign) ∧
    (Occurrence.Node.stmt shifted.fn.body).atPath [0,2] = some (.stmt abIds.clear) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

structure HeaderOps (p : Program) (a : Move.Ids) : Prop where
  send : Move.Bound a p
  read : Reads p a

theorem HeaderOps.ops (code : HeaderOps p a) : Ops p names (Move.view a.field) :=
  ⟨laws _,Move.transferRule code.send,getRule code.read⟩

theorem b : HeaderOps Pair.b Move.localIds := ⟨Move.original,rfl⟩
theorem ab : HeaderOps Pair.ab abIds := ⟨⟨by decide,rfl,rfl,rfl⟩,rfl⟩
theorem ba : HeaderOps Pair.ba Move.localIds := ⟨⟨by decide,rfl,rfl,rfl⟩,rfl⟩

theorem rejectStale : ¬ Move.Bound Move.localIds Pair.ab := by
  intro stale
  have bad := Option.some.inj (stale.lookup.symm.trans ab.send.lookup)
  have id := congrArg (fun f => f.params[1]?.map Param.id) bad
  change some "d2" = some "d34" at id
  contradiction

structure Installed (h p : Program) (a : Move.Ids) : Prop where
  link : Header.Linked h p
  ops : Ops p names (Move.view a.field)
  self : Self p names.transfer (Move.view a.field)

theorem install (library : HeaderOps h a) (link : Header.Linked h p)
    (layout : p.records.filter (·.name == Move.cls) = [a.layout])
    (source : p.funcs.filter (·.name == Move.selected.key) = [a.fn]) :
    Installed h p a :=
  let bound : Move.Bound a p := ⟨library.send.distinct,layout,source,
    (link.constant library.send.lookup).symm.trans library.send.runtime⟩
  ⟨link,HeaderOps.ops ⟨bound,link.function library.read⟩,Move.selfRule bound⟩

theorem transfer : Installed Pair.b Pair.clientTransferB Move.localIds :=
  install b (by constructor <;> first | rfl | decide) rfl rfl

theorem recover : Installed Pair.b Pair.clientRecoverB Move.localIds :=
  install b (by constructor <;> first | rfl | decide) rfl rfl

theorem combinedAB : Installed Pair.ab Pair.clientAB abIds :=
  install ab (by constructor <;> first | rfl | decide) rfl rfl

theorem combinedBA : Installed Pair.ba Pair.clientBA Move.localIds :=
  install ba (by constructor <;> first | rfl | decide) rfl rfl

def transferMain := cpp_select% (definition Pair.clientTransferB "main")
def recoverMain := cpp_select% (definition Pair.clientRecoverB "main")
def abMain := cpp_select% (definition Pair.clientAB "main")
def baMain := cpp_select% (definition Pair.clientBA "main")

def file (base pos : String) := "examples/deterministic/" ++ base ++ ".cpp:" ++ pos
def errorAt (pos : String) (x : Int) :=
  Stmt.block [.ret (some (Unique.Caller.lit pos x))]
def plan : Plan :=
  let atPos := file "transfer"
  ⟨⟨true,atPos "6:7",atPos "6:8",atPos "6:27",errorAt (atPos "6:45") 1⟩,
    ⟨atPos "7:7",atPos "7:23",errorAt (atPos "7:39") 2⟩,atPos "8:10",atPos "8:11"⟩

/-- Execute the real statements left in main after the two declarations. -/
def rest (f : Func) (k : Code) :=
  match f.body with
  | .block (_ :: _ :: ss) => ss.map Instr.exec ++ k
  | _ => k

def left (l f : Nat) : Unique.Site := ⟨"d5",l,f⟩
def right (r g : Nat) : Unique.Site := ⟨"d6",r,g⟩

theorem selectedTail (k : Code) :
    Pair.clientTransferB.funcs[5]? = some transferMain.fn ∧
    rest transferMain.fn k = plan.code names "d5" "d6" k := ⟨rfl,rfl⟩

theorem transferTail {m : Memory} {γ : GName} {l f r g j : Nat} {k : Code} {vs : Stack}
    (ne : l ≠ r) (src : localAt m (left l f)) (dst : localAt m (right r g))
    (full : concrete.supports m (left l f) (some j))
    (empty : concrete.supports m (right r g) none)
    (zero : m.blocks[0]? = some none) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 3 ≤ 2^31) :
    Rule γ Pair.clientTransferB (.live (rest transferMain.fn k) vs m) m
      iprop(concrete.own γ (left l f) (some (j,12)) ∗ concrete.own γ (right r g) none) k vs
      (received concrete γ m (left l f) (right r g) j 12) := by
  rw [(selectedTail k).2]
  exact consume transfer.ops plan rfl ne src dst full empty zero ordinary room

def first : Test :=
  let atPos := file "recover"
  ⟨false,atPos "6:7",atPos "6:7",atPos "6:26",errorAt (atPos "6:44") 1⟩
def retry : Test :=
  let atPos := file "recover"
  ⟨true,atPos "8:7",atPos "8:8",atPos "8:27",errorAt (atPos "8:45") 2⟩
def combined : Test :=
  let atPos := file "combined"
  ⟨true,atPos "9:9",atPos "9:10",atPos "9:29",errorAt (atPos "9:47") 2⟩

/-- Both combined clients and each transfer in the recovery client.
    The judgment covers the selected branch and its expression,
    with arbitrary surrounding code, stack, memory and spatial frame. -/
def CheckedTest (f : Definition p) (index : Nat) (path : List Nat)
    (l r : String) (t : Test) (V : View) : Prop :=
  p.funcs[index]? = some f.fn ∧
  (Occurrence.Node.stmt f.fn.body).atPath path = some (.stmt (t.stmt names l r)) ∧
  ∀ γ m u i v j x y k vs, moves x y = t.yes → u ≠ v →
    localAt m ⟨l,u,i⟩ → localAt m ⟨r,v,j⟩ →
    V.supports m ⟨l,u,i⟩ (Unique.targetOf x) → V.supports m ⟨r,v,j⟩ (Unique.targetOf y) →
    m.blocks[0]? = some none → Object.Ordinary k → m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.exec (t.stmt names l r) :: k) vs m) m
      iprop(V.own γ ⟨l,u,i⟩ x ∗ V.own γ ⟨r,v,j⟩ y) k vs
      (sent V γ m ⟨l,u,i⟩ ⟨r,v,j⟩ x y)

theorem checked {f : Definition p} {n : Nat} {path : List Nat}
    {l r : String} {t : Test} {V : View} (ops : Ops p names V)
    (atMain : p.funcs[n]? = some f.fn)
    (body : (Occurrence.Node.stmt f.fn.body).atPath path = some (.stmt (t.stmt names l r))) :
    CheckedTest f n path l r t V :=
  ⟨atMain,body,fun γ m u i v j x y k vs =>
    send (γ := γ) (m := m) (s := ⟨l,u,i⟩) (d := ⟨r,v,j⟩) (x := x) (y := y)
      (k := k) (vs := vs) ops t⟩

theorem recoverRefuses : CheckedTest recoverMain 5 [2] "d5" "d6" first concrete :=
  checked recover.ops rfl rfl

theorem recoverMoves : CheckedTest recoverMain 5 [4] "d5" "d6" retry concrete :=
  checked recover.ops rfl rfl

theorem mixedAB :
    CheckedTest abMain 19 [2,2] "d38" "d39" combined (Move.view abIds.field) :=
  checked combinedAB.ops rfl rfl

theorem mixedBA :
    CheckedTest baMain 19 [2,2] "d38" "d39" combined concrete :=
  checked combinedBA.ops rfl rfl

#print axioms positions
#print axioms rejectStale
#print axioms transfer
#print axioms recover
#print axioms combinedAB
#print axioms combinedBA
#print axioms transferTail
#print axioms recoverRefuses
#print axioms recoverMoves
#print axioms mixedAB
#print axioms mixedBA

end Owner.Native
