import Theseus.Framework.Physical
import Theseus.Framework.RangeMode

/-! Endpoint facts for arbitrary private stack use above a public prefix.
No claim about the intermediate layout of a live activation is needed. -/
noncomputable section
namespace Theseus.Tests.TraceBuffer
open Framework Framework.Buffer Framework.Physical Logic Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {m store cur : Memory} {a : Addr} {n : Nat} {ops : List Atom}

/-- An empty environment leaves no live private storage. Public scopes
must come from the original caller, as they do for Edits. -/
theorem returned (f : Buffer.Frame m store cur a n []) (scopes : store.scopes = m.scopes) :
    cur = Library.Method.padded store n := by
  have v := f.visible
  have extra := Changes.holes store n (fun _ => False)
  have size : cur.blocks.size = (Library.Method.padded store n).blocks.size := by
    rw [v.size,Library.Method.padded_size,f.limit]
  have blocks : cur.blocks = (Library.Method.padded store n).blocks := by
    apply Array.ext_getElem?
    intro j
    by_cases old : j < m.blocks.size
    · have lt : j < store.blocks.size := by rw [f.limit]; exact old
      exact (f.same j old).symm.trans (Object.holes_at lt n).symm
    by_cases live : j < cur.blocks.size
    · have lo : store.blocks.size ≤ j := by rw [f.limit]; omega
      have hi : j < (Library.Method.padded store n).blocks.size := by rw [← size]; exact live
      exact (v.retired j (by omega) live).trans (extra.retired j lo hi).symm
    rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]
  change Memory.mk cur.blocks cur.scopes =
    Memory.mk (Library.Method.padded store n).blocks store.scopes
  rw [blocks,v.scopes,scopes]

theorem retire (f : Buffer.Frame m store cur a n []) (run : Edits m store ops) :
    Edits m cur (ops ++ [.spend n]) := by
  rw [returned f run.frame.scopes]
  exact run.thenDo (.spend _ _)

/-- Each array step receives the very same block and generation in the
public and active stores. The new history uses the public prefix. -/
theorem dataStep {c : Input} {env : Env} {ys : List Int} {j : Nat} {x : Int}
    (f : Buffer.Frame c.caller store cur c.base n env)
    (run : Edits c.caller store ops) (values : Values c store ys)
    (index : ys[j]? = some x) (y : Int) :
    ∃ b, Slot store (advance c.base j) b c.gen .int .live (.num x) ∧
      Slot cur (advance c.base j) b c.gen .int .live (.num x) ∧ b.elements = none ∧
      Buffer.Frame c.caller (put store (advance c.base j) b (.num y))
        (put cur (advance c.base j) b (.num y)) c.base n env ∧
      Edits c.caller (put store (advance c.base j) b (.num y))
        (ops ++ [.write (advance c.base j) c.gen]) := by
  obtain ⟨b,visible,actual,scalar⟩ := values.atIndex f index
  exact ⟨b,visible,actual,scalar,f.write actual.present j y,
    run.thenDo (.write (w := .num y) visible trivial)⟩

abbrev Post := Env → Nat → List Int → List Atom → Prop

/-- A proof by continuation, as in Buffer.Runs. The extra index records
only caller-visible data accesses performed by these commands. -/
def Run (p : Program) (c : Input) (env : Env) (used : Nat) (ys : List Int)
    (ops : List Atom) (ss : List Stmt) (Q : Post) : Prop :=
  ∀ store cur R k vs w Φ, Buffer.Frame c.caller store cur c.base used env →
    Edits c.caller store ops →
    (∀ env' used' ys' ops' store' cur', Q env' used' ys' ops' →
      Buffer.Frame c.caller store' cur' c.base used' env' → Edits c.caller store' ops' →
      (Holds c ys' store' ∗ R ⊢ wp p (.live k vs cur') w Φ)) →
    (Holds c ys store ∗ R ⊢ wp p (.live (ss.map Instr.exec ++ k) vs cur) w Φ)

namespace Run
variable {p : Program} {c : Input} {env : Env} {ys : List Int} {e l r : Expr}
  {i h : Info} {x y z : Int} {j : Nat} {id : String} {d : Binding}
  {Q : Post} {ss body : List Stmt} {ds : List Binding}

theorem done (post : Q env n ys ops) : Run p c env n ys ops [] Q :=
  fun _ _ _ _ _ _ _ f trace next => next _ _ _ _ _ _ post f trace

theorem sequence (rest : Run p c env n ys ops (body ++ ss) Q) :
    Run p c env n ys ops (.seq body :: ss) Q := by
  intro store cur R k vs w Φ f trace next
  apply To.wp Arguments.seq
  simpa only [List.map_append,List.append_assoc] using!
    rest store cur R k vs w Φ f trace next

theorem block (run : Run p c ([]::env) n ys ops body (fun env' n' ys' ops' =>
    ∃ ds tail, env' = ds::tail ∧ Run p c tail n' ys' ops' ss Q)) :
    Run p c env n ys ops (.block body :: ss) Q := by
  intro store cur R k vs w Φ f trace next
  apply To.wp Arguments.block
  apply run _ _ _ _ _ _ _ f.enter trace
  rintro _ _ _ _ _ _ ⟨ds,tail,rfl,rest⟩ f' trace'
  exact To.wp (To.leave f'.noDtor) (rest _ _ _ _ _ _ _ f'.leave trace' next)

theorem close (rest : Run p c env n ys ops ss Q) :
    Run p c (ds::env) n ys ops [] (fun ρ n' ys' ops' =>
      ∃ ds tail, ρ = ds::tail ∧ Run p c tail n' ys' ops' ss Q) :=
  done ⟨_,_,rfl,rest⟩

theorem decrease (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x-1))
    (rest : Run p c (assign env d.pos (.num (x-1))) n ys ops ss Q) :
    Run p c env n ys ops (.eval (.unary i "--" false (.var h id)) :: ss) Q := by
  intro store cur R k vs w Φ f trace next
  have typed : Shape d.ty (.num x) := by rw [ty]; trivial
  have slot := f.slot hit old typed
  apply To.wp (Exec.discard (Eval.dec (post := false) (Eval.var (f.lookup hit)) result slot.modifiable
    (slot.load (by intro h; cases h)) room (f.scalarWrite hit old typed _)) _ _)
  exact rest _ _ _ _ _ _ _ (f.save (List.mem_of_find?_eq_some hit) _) trace next

theorem write (rhs : Read p c env ys e (.num y))
    (ptr : Read p c env ys l (.ptr c.base)) (idx : Read p c env ys r (.num z))
    (nonnegative : z = ↑j) (index : ys[j]? = some x)
    (rest : Run p c env n (ys.set j y) (ops ++ [.write (advance c.base j) c.gen]) ss Q) :
    Run p c env n ys ops (.eval (.binary i "=" (.binary h "[]" l r) e)::ss) Q := by
  intro store cur R k vs w Φ f trace next
  subst z
  apply Indexed.inspect Holds.values
  intro vals
  obtain ⟨b,visible,actual,scalar,newFrame,newTrace⟩ := dataStep f trace vals index y
  have lhs := eval_subscript (info := h) (ptr _ _ _ f vals) (idx _ _ _ f vals) actual scalar
  apply To.wp (Exec.discard (eval_assign (rhs _ _ _ f vals) lhs actual) _ _)
  refine BIBase.Entails.trans ?_ wp_update
  have tail := rest _ _ R k vs w Φ newFrame newTrace next
  change Holds c (ys.set j y) (put store (advance c.base j) b (.num y)) ∗ R ⊢
    wp p (.live ((ss.map Instr.exec).append k) vs (put cur ⟨c.base.block,c.base.index+j⟩ b (.num y))) w Φ at tail
  unfold Holds at tail
  iintro ⟨H,F⟩
  unfold Holds
  imod slice.update index visible y $$ H with H
  imodintro
  iapply tail $$ [$H $F]

end Run
end Theseus.Tests.TraceBuffer
