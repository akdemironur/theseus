import Theseus.Logic.ReturnRules
import Theseus.Logic.GuardLocal

/-! Automatic record declarations reserve a named destination before
the initializer. The last instruction checks both identity and liveness. -/
namespace Theseus.Library.RecordLocal
open Logic

variable {p : Program} {m mid : Memory} {id cls ctor : String} {i : Info}
    {k : Code} {vs : Stack} {a : Addr} {args : List Expr}

def binding (id cls : String) : Param := ⟨id,.record cls,false⟩

theorem beginCtor (reserve : m.reserveLocal (binding id cls) = .ok (mid,a)) :
    To p (.live (.exec (.seq [.decl (binding id cls) (.construct i ctor args)]) :: k) vs m)
      (.live (.eval (.construct i ctor args) :: .initLocal i (binding id cls) a :: k) vs mid) := by
  refine Arguments.seq.trans (Segment.one ?_ rfl)
  change [startLocal (binding id cls) (.construct i ctor args) k vs m] = _
  simp only [startLocal,reserve]
  rfl

theorem noArgs (ordinary : ctorCode i ctor [] = [.construct i ctor []]) :
    To p (.live (.eval (.construct i ctor []) :: k) vs m)
      (.live (.construct i ctor [] :: k) vs m) := by
  apply Segment.next (w := []) (v := []) (fun _ _ => rfl)
  intro u step
  cases step with
  | construct =>
    simp only [List.zipIdx_nil,ordinary,List.cons_append,List.nil_append]
    exact .refl
  | ctorOrder _ _ order =>
    have mem := mem_permutations_iff.mpr order
    change _ ∈ [[]] at mem
    obtain rfl := List.mem_singleton.mp mem
    simp only [ordinary,List.cons_append,List.nil_append]
    exact .refl

theorem finish (live : m.phaseAt a.block = some .live) :
    To p (.live (.initLocal i (binding id cls) a :: k) (.loc a :: vs) m)
      (.live k vs m) := by
  refine Segment.one ?_ rfl
  change [finishLocal i (binding id cls) a k (.loc a :: vs) m] = _
  have same : (Value.loc a == Value.loc a) = true := by
    change ((a.block == a.block) && (a.index == a.index)) = true
    simp
  simp only [finishLocal,pop,checked,live,same,binding,Bind.bind,Except.bind]
  rfl

end Theseus.Library.RecordLocal
