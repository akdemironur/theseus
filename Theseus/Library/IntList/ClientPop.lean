import Theseus.Library.IntList.ClientMethods
import Theseus.Library.IntList.ClientCleanup
import Theseus.Logic.ManyRules

/-! The empty pop falls through, retaining the original value. The
successful pop returns from the nested block by loading the assigned
output. This bypasses the trailing return and runs scope cleanup. -/
noncomputable section
namespace Theseus.Library.IntList.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {V : View} {m : Memory} {γ : GName} {f : File} {r : Places}
  {old : Int} {post : Logic.Post} {k : Code} {xs ys : List Node} {n : Node}
  {row : Nat} {reply fallback : Expr}

def selected (xs : List Node) (reply : Expr) (k : Code) : Code :=
  if xs.isEmpty then k else .exec (.block [.ret (some reply)]) :: k

def cost (xs : List Node) := if xs.isEmpty then 1 else 2

theorem pop (spec : Spec p V) (c : Context V m f r xs ys)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + cost xs ≤ 2^31)
    (next : ∀ out, Context V out f r xs.tail ys → out.blocks.size = m.blocks.size + cost xs →
      Goal p V γ out f r xs.tail ys ((values xs).headD old) (selected xs reply k) post) :
    Goal p V γ m f r xs ys old (.exec (f.pop row reply) :: k) post := by
  let i := info .bool (f.pos row 7)
  let cont := Instr.choose i [.exec (.block [.ret (some reply)])] [.exec .skip] :: k
  let act := Action.pop r.out 0 old
  let self := addr (f.pos row 7) f.a
  let arg := ref (f.pos row 23) f.out
  have start : To p (.live (.exec (f.pop row reply) :: k) [] m)
      (.live (.eval (.call i popName [self,arg]) :: cont) [] m) := Segment.one rfl rfl
  have step := (spec.invoke act γ m (r.a f) xs cont [] ordinary c.pair.left c.pair.outside room).unary
    (i := i) (self := self) (arg := arg) (receiver c.pair.left c.first _) (Eval.var c.output)
  let F := iprop(V.own γ (r.b f) ys ∗ owner γ r.result .auto .int 1)
  unfold Goal
  apply start.wp
  refine BIBase.Entails.trans ?_ ((step.frame F).use ?_)
  · dsimp only [act,Action.input,F]
    iintro ⟨W,A,B,O,X⟩
    iframe
  intro e out ev
  dsimp only [IntList.post,F]
  iintro ⟨W,⟨%facts,A,X⟩,B,O⟩
  obtain ⟨rfl,rfl,active,effect⟩ := facts
  have pair := c.pair.after active effect (fun _ extra => extra)
  have ctx : Context V out f r xs.tail ys := ⟨pair,c.distinct,effect.scopes.trans c.scopes⟩
  have branch : To p (.live cont [act.result xs] out) (.live (selected xs reply k) [] out) := by
    cases xs with
    | nil => exact To.step rfl rfl (Exec.skip k [])
    | cons => exact Segment.one rfl rfl
  have cont' := next out ctx effect.size
  unfold Goal at cont'
  simp only [resume,List.append_nil,act,Action.output,Action.next]
  dsimp only [act] at branch
  iapply branch.wp cont' $$ [$W $A $B $O $X]

theorem skip (spec : Spec p V) (c : Context V m f r [] ys) (ordinary : Object.Ordinary k)
    (room : m.blocks.size + 1 ≤ 2^31)
    (next : ∀ out, Context V out f r [] ys → out.blocks.size = m.blocks.size + 1 →
      Goal p V γ out f r [] ys old k post) :
    Goal p V γ m f r [] ys old (.exec (f.pop row reply) :: k) post :=
  pop spec c ordinary room next

theorem early (last : Finish p γ n.value post) (spec : Spec p V)
    (c : Context V m f r (n::xs) ys)
    (room : m.blocks.size + 2 + 2 + ys.length + 2 + xs.length ≤ 2^31) :
    Goal p V γ m f r (n::xs) ys old
      (.exec (f.pop row (value (f.pos row 36) f.out)) :: .exec (.ret (some fallback)) :: normal)
      post := by
  refine pop spec c (fun _ _ => rfl) (by change m.blocks.size+2 ≤ 2^31; omega) ?_
  intro out ctx size
  change out.blocks.size = m.blocks.size + 2 at size
  change Context V out f r xs ys at ctx
  have bound : out.blocks.size+2+ys.length+2+xs.length ≤ 2^31 := by omega
  let expr := value (f.pos row 36) f.out
  change Goal p V γ out f r xs ys n.value
    (.exec (.block [.ret (some expr)]) :: .exec (.ret (some fallback)) :: normal) post
  unfold Goal
  iintro ⟨W,A,B,O,X⟩
  ihave %access := Indexed.agreement $$ [$W $X]
  obtain ⟨b,slot⟩ := access
  have name : out.enter.lookup f.out = .ok (.loc r.out) := by
    simpa [Memory.enter,Memory.lookup,List.findSome?,List.lookup] using ctx.output
  have read : Eval p expr out.enter (.num n.value) out.enter :=
    eval_read (Eval.var name) (slot.transport rfl (by exact slot.runtime)) (by intro eq; cases eq)
  have path : To p (.live (.exec (.block [.ret (some expr)]) :: .exec (.ret (some fallback)) :: normal) [] out)
      (.live (.leave :: ending) [.num n.value] out) :=
    Arguments.block.trans ((Arguments.ret read).trans
      ((Arguments.jumpScope rfl).trans (Segment.one rfl rfl)))
  iapply path.wp (leave last spec ctx bound) $$ [$W $A $B $O $X]

end Theseus.Library.IntList.Caller
