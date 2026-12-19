import Theseus.Library.Unique.Read

/-! An empty get in a comparison. Both orders of evaluating the method
and nullptr lead to the false branch. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m : Memory} {s : Site} {k : Code} {vs : Stack}
  {pos value : String} {γ : GName} {reject : Stmt} {i : Info}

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
