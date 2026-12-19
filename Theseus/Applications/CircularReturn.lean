import Theseus.Applications.CircularSave

/-! Final observations may be returned directly or retained in a local. -/
noncomputable section
namespace Theseus.Applications.Circular
open Logic Logic.Indexed Iris Iris.BI Framework Framework.Borrowed Framework.Dialogue Library Library.Ring
open Library.Ring.Client (var read)
local bi (IProp CppGF)

variable {p : Program} {V : View} {A : Attachment} {I : IteratorView} {L : IteratorLifetime I}
  {u o t l q : String} {n j cost budget : Nat} {m out : Memory} {γ : GName}
  {xs ys : List Int} {x answer : Int} {ss : List Stmt} {W : Nat → Prop}

variable {hist : Logic.Word}

theorem finish (api : Spec p V A) (ctx : Base u o n m) (held : A.held (fresh u o n) m)
    (live : V.live (fresh u o n).site n m) :
    heap γ m ∗ rights u o V γ n xs ⊢ wp p (.live returning [.num answer] m) hist (post answer) := by
  obtain ⟨b,hb,hphase⟩ := A.active held
  change m.blocks[2]? = some (some b) at hb
  have actions : m.actions = [("",.loc ⟨2,0⟩)] := by
    have scope : m.scopes =
        [{names := (fresh u o n).scheduled.names,owned := [2,1],exits := [("",.loc ⟨2,0⟩)]},{}] :=
      ctx.scopes
    simp only [Memory.actions,scope,List.filter_cons,hb]
    simp [hphase,Memory.interleaveExits,show (Phase.live != Phase.ended) = true by rfl]
    intro impossible
    cases impossible
  have leave : To p (.live returning [.num answer] m) (.live destroyCode [.num answer] m) := by
    refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num answer] m)
      rfl rfl (Segment.one ?_ rfl)
    change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num answer] m] = _
    simp only [cleanupCode,actions]
    rfl
  exact leave.wp (destroy api ctx.pending held live)

def localReturn (pos id : String) :=
  Stmt.ret (some (.cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (var pos id .int)))

theorem returnValue {b : Block} (name : m.lookup t = .ok (.loc ⟨j,0⟩))
    (slot : Indexed.Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (pos : String) :
    To p (.live (code [localReturn pos t]) [] m) (.live returning [.num x] m) :=
  Arguments.ret (eval_read (Eval.var name) slot (by intro eq; cases eq))

theorem savedReturn (api : Spec p V A) (recover : Recover V A) (equal : x = answer) :
    Run p (focus V A u o n) xs (some ⟨t,j,x⟩) budget [localReturn l t] answer := by
  subst answer
  intro γ m hist ready saved sz
  change Saved u o t n j m at saved
  change Ready V A u o n m at ready
  have held := ready.held
  have live := ready.live
  dsimp only [focus,frame]
  have name : m.lookup t = .ok (.loc ⟨j,0⟩) := by
    simp [Memory.lookup,saved.listing,scopes,names,List.lookup]
    rfl
  have actions := localActions (ids := [j]) saved.listing held
    (by intro i h; simp at h; subst i; exact saved.first)
  have pending : Pending u o n (Dynamic.released m j) := by
    refine (saved.covers.retire saved.first).pending ⟨names u o t j,[j],saved.listing,?_⟩
    intro i h
    simp at h
    subst i
    exact Dynamic.released_at saved.first.active.choose_spec.1
  obtain ⟨held',live'⟩ := saved.first.keepRing recover held live
  have endScope := destroy (γ := γ) (xs := xs) (hist := hist) (answer := x) api pending held' live'
  unfold rights at endScope
  unfold ownedInt
  iintro ⟨H,B,O,F,I⟩
  ihave %fact := Indexed.agreement $$ [$H $I]
  obtain ⟨b,slot⟩ := fact
  have path : To p (.live (code [localReturn l t]) [] m) (.live destroyCode [.num x] (Dynamic.released m j)) :=
    (returnValue name slot l).trans ((localLeave actions x).trans saved.first.leave)
  iapply path.wp wp_update
  have drop := Scalar.release (γ := γ) (x := x) saved.first (V.range live).runtime
  unfold ownedInt at drop
  imod drop $$ [$H $F $I] with H
  imodintro
  iapply endScope $$ [$H $B $O]

theorem readReturn {e : Expr} (api : Spec p V A)
    (read : Read p (focus V A u o n) xs e (.num answer) ys cost)
    (room : budget + cost ≤ 2^31) :
    Run p (focus V A u o n) xs none budget [.ret (some e)] answer := by
  intro γ m hist ready ctx sz
  have beginReturn : To p (.live (code [.ret (some e)]) [] m)
      (.live (.eval e :: returning) [] m) := Segment.one rfl rfl
  apply beginReturn.wp
  refine read γ m returning [] ready (fun _ _ => rfl) (by omega)
    hist (post answer) _ ?_
  intro out ev active step
  exact finish api ((focus V A u o n).after ctx step) active.held active.live

end Theseus.Applications.Circular
