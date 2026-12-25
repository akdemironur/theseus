import Theseus.Library.Unique.ClientSyntax
import Theseus.Logic.PointerTest

/-! Borrow the pointee of a nonempty owner for the full expression
*owner.get(). The public observation does not consume the asset. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m : Memory} {s : Site} {k : Code} {vs : Stack}
  {pos call value : String} {γ : GName} {x : Int} {j : Nat} {b : Block} {reject : Stmt} {i : Info}

theorem receiver (live : V.live m s) (bound : m.lookup s.id = .ok (.loc s.loc)) :
    Eval p (.unary (info (.ptr ty) pos) "&" false
      (.cast (info ty pos .lvalue) "NoOp" (.var (info ty pos .lvalue) s.id))) m (.ptr s.loc) m :=
  Object.addressOf (.cast (.var bound) (by decide) rfl) (V.address live)

theorem designate (t : Target m (some j)) :
    m.designate (.ptr ⟨j,0⟩) = .ok (.loc ⟨j,0⟩) := by
  obtain ⟨b,a,plain⟩ := t
  simp [Memory.designate,Memory.deref,Memory.element,Memory.storageAt,a.nz,a.present,a.extent,a.ty,
    plain.live,plain.elements,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem load (t : Target m (some j)) (cell : Slot m ⟨j,0⟩ b 0 .int .live (.num x)) :
    To p (.live (.unary (info .int pos .lvalue) "*" false ::
        .cast (info .int pos) "LValueToRValue" :: k) (.ptr ⟨j,0⟩ :: vs) m)
      (.live k (.num x :: vs) m) := by
  refine To.step (u := .live (.cast (info .int pos) "LValueToRValue" :: k)
    (.loc ⟨j,0⟩ :: vs) m) ?_ rfl (Segment.one ?_ rfl)
  · change [applyUnary _ "*" false _ _ _] = _
    simp [applyUnary,pop,unaryOp,designate t,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · have loaded := cell.load (by intro h; cases h)
    change [applyCast _ "LValueToRValue" _ _ _] = _
    simp [applyCast,castValue,loaded,pop,checked,Bind.bind,Except.bind,Pure.pure,Except.pure]

def sameRead (V : View) (γ : GName) (m : Memory) (s : Site) (h : Holding) (z : Exit) : Ensures :=
  fun e out ev => iprop(⌜e = z ∧ ev = [] ∧ V.valid out s h ∧
    Post m out 1 (fun _ => False) none⌝ ∗ V.own γ s h)

theorem read_get (get : Get p V) (valid : V.valid m s (some (j,x)))
    (bound : m.lookup s.id = .ok (.loc s.loc)) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31) :
    Rule γ p (.live (.eval (read pos call s.id) :: k) vs m) m (V.own γ s (some (j,x))) k vs
      (sameRead V γ m s (some (j,x)) (.value (.num x))) := by
  intro hist post frame next
  let tail := Instr.unary (info .int pos .lvalue) "*" false ::
    .cast (info .int pos) "LValueToRValue" :: k
  have path : To p (.live (.eval (read pos call s.id) :: k) vs m)
      (.live (.eval (observe call s.id) :: tail) vs m) :=
    To.step rfl rfl (Segment.one rfl rfl)
  apply path.wp
  have rule := (get γ m s (some j) tail vs (fun _ _ => ordinary _ _)
    valid.1 valid.2 room).nullary (i := info (.ptr .int) call) (receiver (pos := call) valid.1 bound)
  refine BIBase.Entails.trans ?_ (rule hist post iprop(asset γ (some (j,x)) ∗ frame) ?_)
  · dsimp only [View.own,targetOf,Option.map_some]
    iintro ⟨W,⟨H,A⟩,F⟩
    iframe
  intro e out ev
  unfold observed
  iintro ⟨W,⟨%facts,H⟩,A,F⟩
  obtain ⟨rfl,rfl,l,t,change⟩ := facts
  simp only [resume,List.append_nil,ptr,tail]
  ihave ⟨X,K⟩ := asset.borrow $$ A
  ihave %value := Indexed.agreement $$ [$W $X]
  obtain ⟨b,slot⟩ := value
  ihave A := K $$ %x X
  have finish := next (.value (.num x)) out []
  dsimp only [resume,sameRead,View.own,targetOf,Option.map_some] at finish
  rw [List.append_nil] at finish
  iapply (load (pos := pos) t slot).wp finish
  iframe W H A F
  ipureintro
  exact ⟨rfl,rfl,⟨l,t⟩,change⟩

/-! An empty get in a comparison. Both orders of evaluating the method
and nullptr lead to the false branch. -/
theorem eval_null : Eval p (null pos) m (.ptr .null) m :=
  Eval.cast Eval.lit (by decide) rfl

private def branchTail (i : Info) (reject : Stmt) (k : Code) :=
  Instr.choose i [.exec reject] [.exec .skip] :: k

private theorem finish (reverse : Bool) (guarded : m.blocks[0]? = some none) :
    To p (.live (.binary (info .bool pos) "!=" reverse :: branchTail (info .bool pos) reject k)
        (.ptr .null :: .ptr .null :: vs) m) (.live k vs m) := by
  refine To.step (u := .live (branchTail (info .bool pos) reject k) (.num 0 :: vs) m) ?_ rfl ?_
  · change [applyBinary (info .bool pos) "!=" reverse (branchTail (info .bool pos) reject k)
        (.ptr .null :: .ptr .null :: vs) m] ++
      (if ("!=" == "==" || "!=" == "!=") && m.unspecifiedEq .null .null then
        [.live (branchTail (info .bool pos) reject k) (boolean ("!=" == "==") :: vs) m] else []) = _
    rw [(null_specified .null guarded).1]
    cases reverse <;> rfl
  · exact To.step (u := .live (.exec .skip :: k) vs m) rfl rfl (Segment.one rfl rfl)

private theorem inspect_get {K : Code} {stack : Stack} (get : Get p V)
    (live : V.live m s) (bound : m.lookup s.id = .ok (.loc s.loc))
    (ordinary : Object.Ordinary K) (room : m.blocks.size + 1 ≤ 2^31)
    (guarded : m.blocks[0]? = some none)
    (suffix : ∀ out : Memory, out.blocks[0]? = some none →
      To p (.live K (.ptr .null :: stack) out) (.live k vs out)) :
    Rule γ p (.live (.eval (observe pos s.id) :: K) stack m) m (V.own γ s none) k vs
      (sameRead V γ m s none .fall) := by
  intro hist post frame next
  have rule := (get γ m s none K stack ordinary live trivial room).nullary
    (i := info (.ptr .int) pos) (receiver (pos := pos) live bound)
  refine BIBase.Entails.trans ?_ (rule hist post frame ?_)
  · dsimp only [View.own,targetOf,Option.map_none,asset]
    iintro ⟨W,⟨H,-⟩,F⟩
    iframe
  intro e out ev
  unfold observed
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,l,t,change⟩ := facts
  have zero := (change.other _ (Array.getElem?_eq_some_iff.mp guarded).choose id (by simp)).trans guarded
  have done := next .fall out []
  dsimp only [resume,sameRead,View.own,targetOf,Option.map_none,asset] at done
  simp only [resume,ptr,List.append_nil] at done ⊢
  iapply (suffix out zero).wp done
  iframe W H F
  ipureintro
  exact ⟨True.intro,True.intro,⟨l,t⟩,change⟩

theorem check_get (get : Get p V) (live : V.live m s) (bound : m.lookup s.id = .ok (.loc s.loc))
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31)
    (guarded : m.blocks[0]? = some none) :
    Rule γ p (.live (.exec (.branch (.binary (info .bool pos) "!=" (observe pos s.id)
      (null value)) reject .skip) :: k) vs m) m (V.own γ s none) k vs
      (sameRead V γ m s none .fall) := by
  intro hist post frame next
  let i := info .bool pos
  let rest := branchTail i reject k
  let l := observe pos s.id
  let r := null value
  have start : To p (.live (.exec (.branch (.binary i "!=" l r) reject .skip) :: k) vs m)
      (.live (.eval (.binary i "!=" l r) :: rest) vs m) := Segment.one rfl rfl
  apply start.wp
  apply wp_next
  intro t ht
  have plan : CoreLife.outgoing p (.live (.eval (.binary i "!=" l r) :: rest) vs m) =
      [.live (.eval l :: .eval r :: .binary i "!=" false :: rest) vs m,
       .live (.eval r :: .eval l :: .binary i "!=" true :: rest) vs m] := rfl
  have mem := CoreLife.mem_outgoing.mpr ht
  rw [plan] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl <;> simp only [RollbackTrace.observe,List.append_nil]
  · exact inspect_get (pos := pos) (K := .eval r :: .binary i "!=" false :: rest) (stack := vs) get live bound (fun _ _ => ordinary _ _) room guarded
      (fun _ zero => (eval_null _ _).trans (finish false zero)) hist post frame next
  · apply To.wp (eval_null _ _)
    exact inspect_get (pos := pos) (K := .binary i "!=" true :: rest) (stack := .ptr .null :: vs) get live bound (fun _ _ => ordinary _ _) room guarded
      (fun _ zero => finish true zero) hist post frame next

end Theseus.Library.Unique.Caller
