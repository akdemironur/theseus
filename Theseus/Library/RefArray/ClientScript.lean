import Theseus.Library.RefArray.ClientMethods
import Theseus.Library.RefArray.Cleanup

/-! The shared open caller rule. The prelude supplies live references
and a lawful lexical scope. Its epilogue must prove actual reclamation
of the earlier locals before the final main return. -/
noncomputable section
namespace Theseus.Library.RefArray.Caller
open Logic Logic.Indexed Logic.Indexed.Automatic Iris Iris.BI
local bi (IProp CppGF)

def reclaimed (m : Memory) := ∀ j : Nat, ∀ b, m.blocks[j]? ≠ some (some b)

def Complete (p : Program) (answer : Int) :=
  ∀ (γ : GName) (Φ : Post),
    (∀ out events, out.scopes = [{}] → reclaimed out →
      iprop(True ⊢ wp p (.live ending [.num answer] out) events Φ)) →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] Φ)

def Exit (p : Program) (f : Local) (d : Template) (n : Nat) (answer : Int) :=
  ∀ b, ScalarExit.SimpleAs b d.ptr →
    ∃ out events, Segment p (.live (f.tail ending) [.num answer] (f.released d b n))
      (.live ending [.num answer] out) events ∧ out.scopes = [{}] ∧ reclaimed out

theorem Complete.verified {p : Program} {answer : Int} (run : Complete p answer) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  intro γ
  apply run
  intro out events sc _
  have empty : out.actions = [] := by simp [Memory.actions,sc,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

variable {α : Type} {p : Program} {m : Memory} {d : Template} {f : Local}
  {E : Element α} {V : View α} {xs ys : List α} {x y z : α} {es : List Expr}
  {γ : GName} {Φ : Post} {t : Tail} {n : Nat} {arr loc useAt : String}

def endProof (p : Program) (answer : Int) (Φ : Post) :=
  ∀ out events, out.scopes = [{}] → reclaimed out →
    iprop(True ⊢ wp p (.live ending [.num answer] out) events Φ)

theorem close (setup : Setup p d V E) (init : Initial p f d E xs es)
    (earlier : f.Earlier) (change : Changes (f.after d (storage d E xs)) m n (f.site d).writes)
    (length : ys.length = d.capacity) (done : Exit p f d n (E.value z))
    (last : endProof p (E.value z) Φ) :
    heap γ m ∗ V.own γ (f.site d) E ys ∗ f.receipt γ d ⊢
      wp p (.live (.leave :: ending) [.num (E.value z)] m) [] Φ := by
  obtain ⟨cells,rfl⟩ := Local.normalize change
  let b := {storage d E xs with cells}
  have size : b.size = d.capacity := by
    simp [b,storage,Pointers.result,Pointers.active,init.handles.length]
  have simple : ScalarExit.SimpleAs b d.ptr := ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
  obtain ⟨out,events,path,scopes,clean⟩ := done b simple
  apply (earlier.leave (b := b) (d := d) (n := n) rfl).wp
  apply path.wp
  refine BIBase.Entails.trans ?_ wp_update
  iintro H
  imod Local.discharge (n := n) (b := b) setup init.nz init.runtime length rfl rfl size $$ H with W
  imodintro
  iapply last out ([] ++ events) scopes clean
  ipureintro
  trivial

def script (f : Local) (d : Template) (arr loc useAt : String) (es : List Expr)
    (t : Tail) (via : Option String) : Code :=
  .exec (Pointers.statement f.data.id arr d.type es) :: .exec (f.init d loc useAt) ::
    (t.statements d f.name via).map Instr.exec ++ finish

theorem execute (spec : Spec p d V E) (setup : Setup p d V E)
    (init : Initial p f d E (ends x xs y) es) (earlier : f.Earlier)
    (idx : (swapped t.calls x xs y)[t.j]? = some z) (fits : Fits t.j)
    (room : f.extent + 3 + t.cost ≤ 2^31)
    (done : Exit p f d t.cost (E.value z)) (last : endProof p (E.value z) Φ) :
    heap γ f.data.before ⊢ wp p (.live (script f d arr loc useAt es t E.via) [] f.data.before) [] Φ := by
  simp only [script,Tail.statements,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append,Function.comp_def]
  have unit : heap γ f.data.before ⊢ heap γ f.data.before ∗ emp := by iintro W; iframe
  refine unit.trans (init.publish (k := (t.calls.map (fun c => Instr.exec (call d f.name c))) ++
    .exec (t.result d f.name E.via) :: finish) (R := iprop(emp)) setup arr loc useAt ?_)
  rintro out rfl live ok
  have phase : Object.Ordinary (.exec (t.result d f.name E.via) :: finish) := fun _ _ => rfl
  unfold Tail.cost at room
  apply exchange_many (calls := t.calls) spec live ok rfl phase (by rw [Local.size]; omega)
  intro mid live' valid change
  apply access spec live' valid change.scopes idx fits (by rw [change.size,Local.size]; omega)
  intro final effect
  have run := close (γ := γ) (ys := swapped t.calls x xs y) (z := z) setup init earlier
    (change.trans effect) valid.length done last
  iintro ⟨W,H,O,-⟩
  iapply run $$ [$W $H $O]

end Theseus.Library.RefArray.Caller
