import Theseus.Library.Queue.ClientCleanup

/-! Induction over source checks. The judgment includes the caller's
current output cell and the remaining append-only allocation budget. -/
noncomputable section
namespace Theseus.Library.Queue.Client
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Return.cost : Return → Nat
  | .out _ => 0
  | .size _ => 1

def Return.answer (xs : List Int) (old : Int) : Return → Int
  | .out _ => old
  | .size _ => xs.length

def expense (ret : Return) : List Test → Nat
  | [] => ret.cost
  | t :: ts => t.cost + expense ret ts

def valid (n : Nat) (ret : Return) (answer : Int) : List Test → List Int → Int → Bool
  | [], xs, old => ret.answer xs old == answer
  | t :: ts, xs, old =>
    t.ok n xs old && valid n ret answer ts (t.after n xs) (t.value xs old)

variable {p : Program} {d : Layout} {s : Site} {j n : Nat} {m : Memory}
  {V : View} {γ : GName} {xs : List Int} {tests : List Test} {ret : Return}
  {answer old : Int}

theorem observe (spec : Spec p V) (live : V.live s n m) (ctx : Context d s j m)
    (room : m.blocks.size + ret.cost ≤ 2^31) :
    heap γ m ∗ rights γ V s n j xs old ⊢
      wp p (.live (rest [.ret (some (d.result ret))]) [] m) [] (post (ret.answer xs old)) := by
  cases ret with
  | out row =>
    have last := finish (γ := γ) (xs := xs) (old := old) (answer := old) spec live ctx
    unfold rights output at last ⊢
    iintro ⟨W,Q,X,O⟩
    ihave %read := Indexed.agreement $$ [$W $X]
    obtain ⟨b,h⟩ := read
    have val := evalOutput (p := p) (row := row) (col := 10) ctx.output h
    have path := Arguments.ret (k := [.leave,.endCall "main" .int]) (vs := []) val
    simp only [rest,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      Layout.result,Return.answer]
    unfold returning at last
    iapply path.wp last $$ [$W $Q $X $O]
  | size row =>
    have path : To p (.live (rest [.ret (some (d.result (.size row)))]) [] m)
        (.live (.eval (d.result (.size row)) :: returning) [] m) := Segment.one rfl rfl
    apply path.wp
    have receiver := evalReceiver (p := p) (observer := true) (pos := d.loc row 10) live ctx.receiver
    have step := (spec.size s 0 n xs).nullary (i := ⟨.int,.prvalue,d.loc row 10⟩)
      (γ := γ) (vs := []) (k := returning) receiver (fun _ _ => rfl) live room
    unfold rights
    simp only [Layout.result,Return.answer]
    iintro ⟨W,Q,F⟩
    iapply step.use (R := iprop(output ⟨j,0⟩ 0 old γ ∗ ownership γ s n j)) (fun out l ch => by
      dsimp only [View.obj]
      iintro ⟨W,Q,-,F⟩
      have last := finish (γ := γ) (xs := xs) (old := old) (answer := xs.length)
        spec l (ctx.after ch)
      unfold rights at last
      iapply last $$ [$W $Q $F])
    dsimp only [View.obj,unitR]
    iframe

theorem script (spec : Spec p V) (live : V.live s n m) (ctx : Context d s j m)
    (room : m.blocks.size + expense ret tests ≤ 2^31)
    (ok : valid n ret answer tests xs old = true) :
    heap γ m ∗ rights γ V s n j xs old ⊢
      wp p (.live (rest (body d tests ret)) [] m) [] (post answer) := by
  induction tests generalizing m xs old with
  | nil =>
    simp only [valid,beq_iff_eq] at ok
    subst answer
    exact observe spec live ctx room
  | cons t ts ih =>
    simp only [valid,Bool.and_eq_true] at ok
    rw [expense] at room
    refine perform spec live ctx (ordinary (body d ts ret)) ok.1 (by omega) ?_
    intro out l c sz
    exact ih l c (by omega) ok.2

end Theseus.Library.Queue.Client
