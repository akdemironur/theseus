import Theseus.Framework.BorrowedBirth

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

variable {e l right : Expr} {expr other arg : Info} {v : Value} {next last : List (Asset α)}
  {reject : Stmt} {u : Int} {w : Nat}

def Effect (p : Program) (api : Protocol α) (s : Scope) (n : Nat) (ds : List (Asset α))
    (e : Expr) (v : Value) (i : Nat) (next : List (Asset α)) :=
  Contract p api → ∀ γ m k (Φ : Post), Context api.family m s n ds → Object.Ordinary k →
    (∀ out, Context api.family out s i next →
      iprop(heap γ out ∗ Wallet api.family γ next ⊢ wp p (.live k [v] out) [] Φ)) →
    iprop(heap γ m ∗ Wallet api.family γ ds ⊢ wp p (.live (.eval e :: k) [] m) [] Φ)

theorem Effect.literal (ok : Theseus.literal expr z = .num z) :
    Effect p api s n ds (.lit expr z) (.num z) n ds := by
  intro _ γ m k Φ ctx _ tail
  rw [← ok] at tail
  exact To.wp (Eval.lit k []) (tail m ctx)

theorem Effect.read (nameAt : Located s name j) (sel : Select j ds (.data j [z]) rest) :
    Effect p api s n ds (.cast expr "LValueToRValue" (.var other name)) (.num z) n ds := by
  intro _ γ m k Φ ctx _ tail
  have get : heap γ m ∗ Wallet api.family γ ds ⊢
      ⌜∃ b, Slot m (atSlot j) b 0 .int .live (.num z)⌝ := by
    refine BIBase.Entails.trans (sep_mono_right sel.get) ?_
    rw [Token,slice]
    iintro ⟨W,⟨-,A,-⟩,-⟩
    iapply Indexed.agreement $$ [$W $A]
  iintro H
  ihave %found := get $$ H
  obtain ⟨b,cell⟩ := found
  have read : Eval p (.cast expr "LValueToRValue" (.var other name)) m (.num z) m :=
    Indexed.eval_read (Eval.var (ctx.lookup nameAt)) cell (by intro h; cases h)
  iapply (read k []).wp (tail m ctx) $$ H

theorem Effect.notTrue (step : Effect p api s n ds e (.num 1) i next) :
    Effect p api s n ds (.unary expr "!" false e) (.num 0) i next := by
  intro spec γ m k Φ h ordinary tail
  apply To.wp (t := .live (.eval e :: .unary expr "!" false :: k) [] m) (Segment.one rfl rfl)
  apply step spec γ m (.unary expr "!" false :: k) Φ h (fun m v => ordinary m v)
  intro out ctx
  exact To.wp (Segment.one rfl rfl) (tail out ctx)

theorem Effect.no (left : Effect p api s n ds l (.num 0) i next)
    (rhs : Effect p api s i next right (.num 0) w last) :
    Effect p api s n ds (.binary expr "||" l right) (.num 0) w last := by
  intro spec γ m k Φ h ordinary tail
  apply To.wp (t := .live (.eval l :: .choose expr [.push (.num 1)] [.eval right] :: k) [] m)
    (Segment.one rfl rfl)
  apply left spec γ m (.choose expr [.push (.num 1)] [.eval right] :: k) Φ h (fun m v => ordinary m v)
  intro mid ctx
  exact To.wp (Segment.one rfl rfl) (rhs spec _ _ _ _ ctx ordinary tail)

theorem Effect.equal (nameAt : Located s name j) (sel : Select j ds (.data j [u]) rest)
    (same : u = z) (lit : Theseus.literal arg z = .num z)
    (ord : Scalar.region? p ⟨.bool,.prvalue,loc⟩ "!=" (.cast expr "LValueToRValue" (.var other name)) (.lit arg z) = none) :
    Effect p api s n ds (.binary ⟨.bool,.prvalue,loc⟩ "!="
      (.cast expr "LValueToRValue" (.var other name)) (.lit arg z)) (.num 0) n ds := by
  subst u
  intro _ γ m k Φ ctx _ tail
  have get : heap γ m ∗ Wallet api.family γ ds ⊢
      ⌜∃ b, Slot m (atSlot j) b 0 .int .live (.num z)⌝ := by
    refine BIBase.Entails.trans (sep_mono_right sel.get) ?_
    rw [Token,slice]
    iintro ⟨W,⟨-,A,-⟩,-⟩
    iapply Indexed.agreement $$ [$W $A]
  iintro H
  ihave %found := get $$ H
  obtain ⟨b,cell⟩ := found
  have read : Eval p (.cast expr "LValueToRValue" (.var other name)) m (.num z) m :=
    Indexed.eval_read (Eval.var (ctx.lookup nameAt)) cell (by intro h; cases h)
  have test : Eval p (.binary ⟨.bool,.prvalue,loc⟩ "!="
      (.cast expr "LValueToRValue" (.var other name)) (.lit arg z)) m (.num 0) m := by
    refine Eval.binary read (by rw [←lit]; exact Eval.lit) rfl rfl ord ?_
    have ok : comparison "!=" z z = .ok (.num 0) := by simp [comparison,boolean]
    simp [binaryOp,show isAssign "!=" = false from rfl,binaryValue,integerOp,ok,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  iapply (test k []).wp (tail m ctx) $$ H

theorem ordinary (ss : List Stmt) : Object.Ordinary (code ss) := by
  intro m v
  induction ss with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem Plan.guard (condition : Effect p api s n ds e (.num 0) i next)
    (tail : Plan p api s i next ss answer) :
    Plan p api s n ds (.branch e reject .skip :: ss) answer := by
  intro spec γ m h
  apply To.wp (t := .live (.eval e :: .choose e.info [.exec reject] [.exec .skip] :: code ss)
    [] m) (Segment.one rfl rfl)
  apply condition spec γ m (.choose e.info [.exec reject] [.exec .skip] :: code ss) _ h (fun m v => ordinary ss m v)
  intro out ctx
  exact To.wp (To.step rfl rfl (Exec.skip (code ss) [])) (tail spec _ _ ctx)

theorem Plan.returnValue (value : Effect p api s n ds e (.num z) i next) (correct : z = answer)
    (finish : Return p api s i next answer) :
    Plan p api s n ds [.ret (some e)] answer := by
  subst z
  intro spec γ m h
  apply To.wp (t := .live (.eval e :: returning) [] m) (Segment.one rfl rfl)
  exact value spec γ m returning _ h (fun _ _ => rfl) (finish spec γ)

end Theseus.Framework.Borrowed
