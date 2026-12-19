import Theseus.Framework.BorrowedEffects

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

variable {call addr obj arg cast : Info} {v : Value} {other : List (Asset α)}
  {u : Int} {recv : String} {k : Code} {Φ : Post}

theorem receiver (ctx : Context F m s n ds) (live : F.live r m)
    (lookup : Located s recv j) (root : j = r.root) (ptr : addr.ty = .ptr (.record F.cls)) :
    Eval p (.unary addr "&" false (.var obj recv)) m (.ptr (atSlot r.root)) m := by
  subst j
  cases addr
  simp only at ptr
  subst_vars
  exact Object.addressOf (Eval.var (ctx.lookup lookup)) (F.address live)

theorem use (ctx : Context F m s n ds)
    (selected : Select j ds (.object r x) rest)
    (callRule : Apply γ p e m k [] (F.view r) x y v cost W noExtra noExtra)
    (writes : ∀ i, W i → r.owns F.width i)
    (sep : Separate F.width (.object r x) rest)
    (tail : ∀ out, Context F out s (n+cost) (.object r y::rest) →
      iprop(heap γ out ∗ Wallet F γ (.object r y::rest) ⊢ wp p (.live k [v] out) [] Φ)) :
    heap γ m ∗ Wallet F γ ds ⊢ wp p (.live (.eval e :: k) [] m) [] Φ := by
  have part := selected.get (F := F) (γ := γ)
  rw [Token] at part
  refine BIBase.Entails.trans (sep_mono_right part) ?_
  refine BIBase.Entails.trans ?_ (callRule.use
    (R := iprop(owner γ r.base .auto .int r.size ∗ Wallet F γ rest)) ?_)
  · dsimp only [Family.view,noExtra]
    iintro ⟨W,⟨O,A⟩,F⟩
    iframe
  intro out live ch
  have done := tail out ((ctx.perm selected.perm).call ch live writes sep)
  rw [Wallet,Token] at done
  dsimp only [Family.view,noExtra]
  iintro ⟨W,Q,-,A,F⟩
  iapply done
  iframe

private theorem matching {β : Type} {opts : List β} {key : β → String} {op : β}
    (hit : opts.filter (fun o => key o == name) = [op]) : op ∈ opts ∧ key op = name := by
  have mem : op ∈ opts.filter (fun o => key o == name) := hit.symm ▸ List.mem_singleton_self _
  simpa using List.mem_filter.mp mem

theorem Effect.pass {op : ValueMethod α}
    (matchKey : api.values.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (lit : Theseus.literal arg z = .num z) (fits : Fits z)
    (room : n + op.cost ≤ 2^31) (sep : Separate api.family.width (.object r x) rest)
    (returns : op.result r.size x z = v) :
    Effect p api s n ds (.call call name [.unary addr "&" false (.var obj recv),.lit arg z])
      v (n+op.cost) (.object r (op.next r.size x z)::rest) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := ValueMethod.name) matchKey
  subst v
  obtain ⟨W,writes,rule⟩ := spec.pass _ mem r x z fits
  obtain ⟨live,_⟩ := (h.perm selected.perm).valid _ (.head _)
  have val : Eval p (.lit arg z) m (.num z) m := by rw [← lit]; exact Eval.lit
  exact use h selected (rule.unary (receiver h live lookup root ptr) val ordinary live
    (by rw [h.size]; exact room)) writes sep tail

theorem Effect.observe {op : Observer α}
    (matchKey : api.observers.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (room : n + op.cost ≤ 2^31) (sep : Separate api.family.width (.object r x) rest) :
    Effect p api s n ds (.call call name
      [.unary addr "&" false (.cast cast "NoOp" (.var obj recv))])
      (.num (op.result r.size x)) (n+op.cost) (.object r x::rest) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := Observer.name) matchKey
  obtain ⟨live,_⟩ := (h.perm selected.perm).valid _ (.head _)
  have self : Eval p (.unary addr "&" false (.cast cast "NoOp" (.var obj recv)))
      m (.ptr (atSlot r.root)) m := by
    subst j
    cases addr
    simp only at ptr
    subst_vars
    exact Object.addressOf (Eval.cast (Eval.var (h.lookup lookup)) (by decide) rfl)
      (api.family.address live)
  exact use h selected ((spec.query _ mem r x).nullary self ordinary live
    (by rw [h.size]; exact room)) (fun _ => False.elim) sep tail

theorem Effect.output {op : RefMethod α}
    (matchKey : api.refs.filter (fun o => o.name == name) = [op])
    (lookup : Located s recv j) (selected : Select j ds (.object r x) rest)
    (cell : Located s id i) (target : Select i rest (.data i [z]) other)
    (root : j = r.root) (ptr : addr.ty = .ptr (.record api.family.cls))
    (room : n + op.cost ≤ 2^31) (distinct : ¬r.owns api.family.width i)
    (sep : Separate api.family.width (.object r x) other)
    (apart : Separate api.family.width (.data i [z]) other)
    (returns : op.result r.size x z = v) :
    Effect p api s n ds (.call call name [.unary addr "&" false (.var obj recv),.var arg id])
      v (n+op.cost) (.object r (op.next r.size x z)::.data i [op.write r.size x z]::other) := by
  intro spec γ m k Φ h ordinary tail
  obtain ⟨mem,rfl⟩ := matching (key := fun o : RefMethod α => o.name) matchKey
  subst v
  have perm := selected.perm.trans (List.Perm.cons _ target.perm)
  have ctx := h.perm perm
  obtain ⟨W,writes,rule⟩ := spec.output _ mem r x i z distinct
  obtain ⟨live,_⟩ := ctx.valid _ (.head _)
  have loc : Eval p (.var arg id) m (.loc (atSlot i)) m := Eval.var (h.lookup cell)
  have step := rule.unary (i := call) (γ := γ) (vs := []) (receiver (obj := obj) h live
    lookup root ptr) loc ordinary live (by rw [h.size]; exact room)
  have part := Wallet.perm (F := api.family) (γ := γ) perm
  simp only [Wallet,Token,slice,List.length_cons,List.length_nil] at part
  let frame := iprop(owner γ r.base .auto .int r.size ∗ owner γ i .auto .int 1 ∗
    Wallet api.family γ other)
  refine BIBase.Entails.trans (sep_mono_right part) ?_
  refine BIBase.Entails.trans ?_ (step.use (R := frame) ?_)
  · dsimp only [Family.view,reference,frame]
    iintro ⟨W,⟨Q,A⟩,⟨O,X,-⟩,F⟩
    iframe
  intro out active change
  have done := tail out (ctx.output change active writes sep apart)
  simp only [Wallet,Token,slice,List.length_cons,List.length_nil] at done
  dsimp only [Family.view,reference,frame]
  iintro ⟨W,Q,X,A,O,F⟩
  iapply done
  iframe

end Theseus.Framework.Borrowed
