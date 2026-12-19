import Theseus.Library.Queue.ClientContext

/-! A public rule for one checked update. Resources cross both the method
call and the short-circuit test. The output load is justified with the
post-call ticket, including on the empty-queue path. -/
noncomputable section
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def intOK (x : Int) := decide (-2147483648 ≤ x ∧ x ≤ 2147483647)

namespace Test
variable (t : Test)

def ok (n : Nat) (xs : List Int) (old : Int) : Bool := match t.op with
  | .push x => intOK x && t.accepted == decide (xs.length < n)
  | .pop v => (t.accepted == !xs.isEmpty) && match v with
    | some x => intOK x && popped xs old == x
    | none => true

def cost := match t.op with | .push _ => 2 | .pop _ => 1

def after (n : Nat) (xs : List Int) := match t.op with
  | .push x => pushes n xs x
  | .pop _ => xs.tail

def value (xs : List Int) (old : Int) := match t.op with
  | .push _ => old
  | .pop _ => popped xs old

end Test

def ownership (γ : GName) (s : Site) (n j : Nat) :=
  iprop(owner γ j .auto .int 1 ∗ owner γ s.base.block .auto .int n)

def rights (γ : GName) (V : View) (s : Site) (n j : Nat) (xs : List Int) (old : Int) :=
  iprop(V.own s 0 n γ xs ∗ output ⟨j,0⟩ 0 old γ ∗ ownership γ s n j)

variable {p : Program} {d : Layout} {s : Site} {j n : Nat} {m : Memory}
  {V : View} {t : Test} {xs : List Int} {old : Int} {γ : GName}
  {k : Code} {Φ : Post} {b : Block}

theorem Test.resume (valid : t.ok n xs old = true) (ctx : Context d s j m)
    (cell : Slot m ⟨j,0⟩ b 0 .int .live (.num (t.value xs old))) :
    To p (.live (t.tail d k) [boolean t.accepted] m) (.live k [] m) := by
  apply t.pass
  intro e eq
  cases op : t.op with
  | push => simp [mismatch,op] at eq
  | pop check =>
    cases check with
    | none => simp [mismatch,op] at eq
    | some x =>
      simp [mismatch,op] at eq
      simp [ok,op,intOK] at valid
      obtain ⟨_,bound,same⟩ := valid
      rw [value,op,same] at cell
      subst e
      exact evalEqual ctx.output cell bound

theorem perform (spec : Spec p V) (live : V.live s n m) (ctx : Context d s j m)
    (ok : Object.Ordinary k) (valid : t.ok n xs old = true)
    (room : m.blocks.size + t.cost ≤ 2^31)
    (next : ∀ out, V.live s n out → Context d s j out →
      out.blocks.size = m.blocks.size + t.cost →
      iprop(heap γ out ∗ rights γ V s n j (t.after n xs) (t.value xs old) ⊢
        wp p (.live k [] out) [] Φ)) :
    heap γ m ∗ rights γ V s n j xs old ⊢
      wp p (.live (.exec (t.statement d) :: k) [] m) [] Φ := by
  have receiver := evalReceiver (p := p) (observer := false) (pos := t.pos d) live ctx.receiver
  have ordinary := t.ordinary d k ok
  apply To.wp (t.enter d k)
  have cont : ∀ out, V.live s n out → Context d s j out →
      out.blocks.size = m.blocks.size + t.cost →
      iprop(heap γ out ∗ rights γ V s n j (t.after n xs) (t.value xs old) ⊢
        wp p (.live (t.tail d k) [boolean t.accepted] out) [] Φ) := by
    intro out l c size
    have proceed := next out l c size
    unfold rights output at proceed ⊢
    iintro ⟨W,Q,X,F⟩
    ihave %read  := Indexed.agreement $$ [$W $X]
    obtain ⟨b,h⟩ := read
    iapply (Test.resume valid c h).wp proceed $$ [$W $Q $X $F]
  unfold Test.call
  unfold rights at cont ⊢
  cases op : t.op with
  | push x =>
    simp only [Test.ok,op,intOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
    simp only [Test.arg,Test.name,Test.cost,Test.after,Test.value,op] at room cont ⊢
    have step := (spec.push s 0 n xs x valid.1).unary (i := t.info d) (γ := γ) (vs := [])
      receiver (evalLiteral (pos := d.loc t.row (t.col+11)) valid.1) ordinary live room
    rw [valid.2] at cont
    iintro ⟨W,Q,F⟩
    iapply step.use (R := iprop(output ⟨j,0⟩ 0 old γ ∗ ownership γ s n j)) (fun out l ch => by
      dsimp only [View.obj]
      iintro ⟨W,Q,-,F⟩
      iapply cont out l (ctx.after ch) ch.size $$ [$W $Q $F])
    dsimp only [View.obj,unitR]
    iframe
  | pop checked =>
    have accepted : t.accepted = !xs.isEmpty := by
      simp only [Test.ok,op,Bool.and_eq_true,beq_iff_eq] at valid
      exact valid.1
    simp only [Test.arg,Test.name,Test.cost,Test.after,Test.value,op] at room cont ⊢
    have arg : Eval p (d.variableAt t.row (t.col+10)) m (.loc ⟨j,0⟩) m := .var ctx.output
    have step := (spec.pop s 0 n xs _ 0 old ctx.outside).unary (i := t.info d) (γ := γ)
      (vs := []) receiver arg ordinary live room
    rw [accepted] at cont
    exact step.use (R := ownership γ s n j) (fun out l ch => cont out l (ctx.after ch) ch.size)

end Theseus.Library.Queue.Client
