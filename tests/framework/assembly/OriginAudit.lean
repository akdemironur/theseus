import Origin
import tests.framework.KernelDeps

namespace AssemblyOrigin.Audit
open Theseus Framework Pair
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Two sources may have identical ABI inventories before and after a
path collision. Compare the file column independently of those names. -/
def conflict : Declarations a :=
  ⟨a_declarations.files.map (fun g => (owner,g.2))⟩

theorem pathCollision :
    keys conflict = keys a_declarations ∧ ¬ Apart conflict b_declarations :=
  ⟨rfl,fun h => h.origins owner (by decide) (by decide)⟩

/-- Each row of BA is genuine but in the wrong aggregate order. -/
def switched : Declarations ab := ⟨ba_declarations.files⟩

theorem wrongOrder :
    switched.files ≠ ab_declarations.files ∧ ¬ Covered switched deleted [] := by
  constructor
  · intro same
    have bad := congrArg (fun fs => (fs.map Prod.fst).head?) same
    change some owner = some "examples/deterministic/a/accumulator.hpp" at bad
    exact (by decide : owner ≠ "examples/deterministic/a/accumulator.hpp") (Option.some.inj bad)
  · intro h
    have bad := congrArg List.head? h.ordered
    change some "_ZN11AccumulatorC1Ei" = some "_ZN9OwnerCellC1EPi" at bad
    exact (by decide : "_ZN11AccumulatorC1Ei" ≠ "_ZN9OwnerCellC1EPi") (Option.some.inj bad)

/-- Repeating only a missing declaration cannot change the emitted
function list. Uniqueness still rejects the doubled ABI occurrence. -/
def repeated : Declarations b :=
  ⟨b_declarations.files ++ [(owner,[("CXXConstructorDecl","OwnerCell",copyKey,
    "void (const OwnerCell &)")])]⟩

theorem keyCollision :
    b.funcs.map Func.name = (keys repeated).filter (fun k => !deleted.contains k) ∧
    ¬ Covered repeated deleted [] :=
  ⟨rfl,fun h => (by decide : ¬ (keys repeated).Nodup) h.unique⟩

/-- Mutate the dispatch table alone by appending a function under a
formerly absent key. The old source declarations can no longer justify
an absence at this key. -/
def forged (p : Program) (k : String) : Program :=
  {p with funcs := p.funcs ++ [{b.funcs[1] with name := k}]}

theorem falseAbsence {p : Program} {k : String} (mem : k ∈ deleted)
    (d : Declarations (forged p k)) : ¬ Missing d := by
  intro h
  let fn := {b.funcs[1] with name := k}
  have atEnd : fn ∈ (forged p k).funcs :=
    List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl))
  have occurs : fn ∈ (Binding.read (forged p k) k).functions :=
    List.mem_filter.mpr ⟨atEnd,by change (k == k) = true; simp⟩
  rw [(h.absent mem).1] at occurs
  exact List.not_mem_nil occurs

theorem forgedClients :
    ¬ Missing (p := forged Pair.clientAB copyKey) ⟨clientAB_declarations.files⟩ ∧
    ¬ Missing (p := forged Pair.clientBA assignKey) ⟨clientBA_declarations.files⟩ :=
  ⟨falseAbsence (by decide) _,falseAbsence (by decide) _⟩

/-- The sole exception is an actual client entry and has no header label. -/
theorem entry :
    (Binding.read Pair.clientAB "main").functions = [Pair.clientAB.funcs[19]] ∧
    (Binding.read Pair.clientBA "main").functions = [Pair.clientBA.funcs[19]] ∧
    "main" ∉ keys clientAB_declarations ∧ "main" ∉ keys clientBA_declarations :=
  ⟨rfl,rfl,coveredClientAB.fresh _ (by decide),coveredClientBA.fresh _ (by decide)⟩

#print axioms origins
#print axioms Covered.association
#print axioms Covered.realized
#print axioms Missing.absent
#print axioms pathCollision
#print axioms wrongOrder
#print axioms keyCollision
#print axioms falseAbsence
#print axioms forgedClients
#print axioms entry

open Lean Theseus.Tests in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``origins] [`AssemblyOrigin.Audit,`Blocks,`ShiftTest]
    [``filesAB,``filesBA,``AssemblyOrigin.clientAB,``AssemblyOrigin.clientBA,``apart,
     ``coveredA,``coveredB,``coveredAB,``coveredBA,``coveredClientAB,``coveredClientBA,
     ``missingB,``missingAB,``missingBA,``missingClientAB,``missingClientBA,``Binding.read,
     ``Pair.a_declarations,``Pair.b_declarations,``Pair.ab_declarations,
     ``Pair.ba_declarations,``Pair.clientAB_declarations,``Pair.clientBA_declarations]
  checkPass env [``forgedClients] [``origins] [``falseAbsence,``Missing.absent,``Binding.read]

end AssemblyOrigin.Audit
