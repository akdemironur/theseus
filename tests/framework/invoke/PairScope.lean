import tests.framework.invoke.Region

/-! A lexical block with two arbitrary constructor statements,
followed by a checked ownership transfer. Only the declaration
contract introduces fresh ownership. -/
noncomputable section
namespace InvokeCases.Region
open Theseus Theseus.Library Theseus.Framework.Invoke Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
open Owner.Client (Ops Active Test disposed)
local bi (IProp CppGF)

def sample (count : Nat) : Memory := { blocks := Array.replicate count none }

theorem run {p : Program} {b : Owner.Names} {W : Owner.View}
    {first second call : Stmt} {J : Memory → Memory → Prop} {cost base : Nat}
    {s d : Memory → Unique.Site} {h : Memory → Unique.Holding}
    (ops : Ops p b W) (active : Active W) (destroy : Owner.Destroy p b.destroy W)
    (declare : ∀ γ m k vs, m.blocks[0]? = some none → m.constantFloor = none →
      Object.Ordinary k → m.blocks.size + cost ≤ 2^31 →
      Rule γ p (.live (.exec first :: .exec second :: k) vs m.enter) m.enter iprop(emp) k vs
        (fun e out word => iprop(⌜e = .fall ∧ word = [] ∧ J m out⌝ ∗
          W.own γ (s m) (h m) ∗ W.own γ (d m) none)))
    (t : Test) (checks : t.yes = true)
    (matchesCall : ∀ m, t.stmt b (s m).id (d m).id = call)
    (owned : ∀ m, (h m).isSome = true)
    (fresh : ∀ m, Fresh m (s m) (d m) ((h m).getD (0,0)).1 cost)
    (expose : ∀ m out, J m out →
      Entered b W m out (s m) (d m) ((h m).getD (0,0)).1 cost)
    (ready : ∀ m : Memory, m.blocks.size = base →
      (s m).root = (s (sample base)).root ∧ (d m).root = (d (sample base)).root) :
    Scoped p (.block [first,second,call]) base (cost+3)
      (disposed b (s (sample base)) (d (sample base))) := by
  intro γ m k vs size zero rt ordinary room prior post frame next
  let body := Instr.exec call :: .leave :: k
  have enter : To p (.live (.exec (.block [first,second,call]) :: k) vs m)
      (.live (.exec first :: .exec second :: body) vs m.enter) := Arguments.block
  apply enter.wp
  refine BIBase.Entails.trans ?_
    (declare γ m body vs zero rt ordinary (by omega) prior post frame ?_)
  · iintro ⟨H,E,F⟩
    iframe E F
    iapply heap.transport (m := m) (out := m.enter) (fun _ _ h => h) rt $$ H
  intro e opened word
  iintro ⟨H,⟨%facts,S,D⟩,F⟩
  obtain ⟨rfl,rfl,init⟩ := facts
  have st := expose _ _ init
  have freshM := fresh m
  have untouched := (st.prior _ (Array.getElem?_eq_some_iff.mp zero).choose).trans zero
  have slots := st.size
  obtain ⟨⟨j,x⟩,eq⟩ := Option.isSome_iff_exists.mp (owned m)
  rw [eq] at st freshM
  have send := Owner.Client.send (k := .leave :: k) (vs := vs) (γ := γ)
    (x := some (j,x)) (y := none) ops t checks.symm freshM.separate st.left st.right
    st.full st.empty untouched ordinary (by omega)
  rw [matchesCall] at send
  simp only [resume,body,List.append_nil]
  have events : disposed b (s m) (d m) = disposed b (s (sample base)) (d (sample base)) := by
    obtain ⟨l,r⟩ := ready m size
    simp only [disposed,Unique.Site.loc,l,r]
  simp only [eq]
  iapply send prior post frame (fun e mid ev => by
    simp only [Owner.Client.sent,Owner.source,Owner.destination,Owner.moves,
      Option.isSome_some,Option.isNone_none,Bool.and_self,↓reduceIte,Unique.targetOf,
      Option.map_some,Option.map_none,_root_.true_and]
    iintro ⟨H,⟨%facts,S,D⟩,F⟩
    obtain ⟨rfl,rfl,l,r,effect⟩ := facts
    have finish := close (k := k) (vs := vs) (γ := γ) (j := j)
      ops active destroy freshM st effect l r rt (by rw [effect.size]; omega) x
    rw [events] at finish
    simp only [resume,List.append_nil]
    iapply finish prior post frame next $$ [$H $S $D $F]) $$ [$H $S $D $F]

end InvokeCases.Region
