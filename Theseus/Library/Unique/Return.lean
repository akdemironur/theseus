import Theseus.Library.Unique.ContextStart

/-! A successful client must reach a return continuation with no live
storage. The stronger continuation theorem is independent of main's
return-value postcondition. -/
noncomputable section
namespace Theseus.Library.Unique.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)
def ending : Code := [.jump .ret,.endCall "main" .int]
def normal : Code := [.leave,.endCall "main" .int]

def Finish (p : Program) (γ : GName) (answer : Int) (post : Logic.Post) :=
  ∀ (out : Memory) (events : Word), out.scopes = [{}] → reclaimed out →
    iprop(heap γ out ⊢ wp p (.live ending [.num answer] out) events post)

def Complete (p : Program) (answer : Int) :=
  ∀ (γ : GName) (post : Logic.Post), Finish p γ answer post →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] post)

variable {p : Program} {V : View} {m : Memory} {xs : List Item} {γ : GName}
  {x : Int} {j : Nat} {post : Logic.Post} {s : Site} {pos call : String}

theorem Complete.verified (run : Complete p x) :
    VerifiedMain p (· = x) (fun _ => False) := by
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

theorem leave_return (finish : Finish p γ x post) (spec : Spec p V)
    (c : Context V [{}] m xs) (room : m.blocks.size + xs.length ≤ 2^31) :
    heap γ m ∗ V.items γ xs ⊢ wp p (.live (.jump .ret :: normal) [.num x] m) [] post := by
  have next : To p (.live (.jump .ret :: normal) [.num x] m)
      (.live (.leave :: ending) [.num x] m) := Segment.one rfl rfl
  apply next.wp
  refine (spec.destroy.leave c.live c.scopes rfl room).use ?_
  intro e out ev
  iintro ⟨W,%facts⟩
  obtain ⟨rfl,rfl,mid,endScope,rfl⟩ := facts
  simp only [resume,List.nil_append]
  iapply finish {mid with scopes := [{}]} (entries xs) rfl (endScope.empty c.cover) $$ W

theorem read_return (finish : Finish p γ x post) (spec : Spec p V)
    (c : Context V [{}] m (⟨s,some (j,x)⟩::xs))
    (bound : m.lookup s.id = .ok (.loc s.loc))
    (room : m.blocks.size + (xs.length + 2) ≤ 2^31) :
    heap γ m ∗ V.items γ (⟨s,some (j,x)⟩::xs) ⊢
      wp p (.live (.exec (.ret (some (read pos call s.id))) :: normal) [] m) [] post := by
  have path : To p (.live (.exec (.ret (some (read pos call s.id))) :: normal) [] m)
      (.live (.eval (read pos call s.id) :: .jump .ret :: normal) [] m) := Segment.one rfl rfl
  apply path.wp
  have rule := read_get (γ := γ) (k := .jump .ret :: normal) (vs := [])
    (pos := pos) (call := call) (s := s) (j := j) (x := x)
    spec.get (c.live _ (.head _)) bound (fun _ _ => rfl) (by omega)
  rw [View.items]
  refine (rule.frame (V.items γ xs)).use ?_
  intro e out ev
  unfold sameRead
  iintro ⟨W,⟨%facts,H⟩,T⟩
  obtain ⟨rfl,rfl,_,step⟩ := facts
  simp only [resume,List.nil_append]
  have leave := leave_return finish spec (c.read step) (by rw [step.size,List.length_cons]; omega)
  rw [View.items] at leave
  iapply leave $$ [$W $H $T]

end Theseus.Library.Unique.Caller
