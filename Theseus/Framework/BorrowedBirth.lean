import Theseus.Framework.BorrowedStart

noncomputable section
namespace Theseus.Framework.Borrowed
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α : Type} {F : Family α} {api : Protocol α} {p : Program} {m out : Memory}
  {s : Scope} {n j i k cost : Nat} {r : Instance} {x y : α} {W : Nat → Prop} {γ : GName}
  {a b : Asset α} {ds rest : List (Asset α)} {xs ys : List Int} {ss : List Stmt}
  {id name loc : String} {answer z : Int}

variable {arg decl use : Info}

theorem Context.built (h : Context F m s n (.data i (List.replicate j 0)::ds))
    (made : Built F m out s id) (live : F.live ⟨id,n,i,j⟩ out) :
    Context F out (schedule s id n) (n + F.cost) (.object ⟨id,n,i,j⟩ x::ds) := by
  have plain : Plain m i j := by
    have hb : Plain m i (List.replicate j (0 : Int)).length := h.valid _ (.head _)
    simpa using hb
  have rt : out.constantFloor = none := by
    simpa [Memory.constantFloor,h.scopes,made.scopes,schedule,Memory.schedule,declare] using
      (show m.constantFloor = none from h.runtime)
  refine ⟨by rw [made.scopes,h.size],rt,by rw [made.size,h.size],
    by have := h.positive; omega,?_,?_⟩
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact ⟨live,plain.transport (made.prior _ plain.bound)⟩
    exact (h.valid _ (.tail _ mem)).extend rt made.prior
  · intro k b hb
    by_cases old : k < m.blocks.size
    · obtain ⟨u,mem,slot⟩ := h.cover k b ((made.prior k old).symm.trans hb)
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_,.head _,Or.inr slot⟩
      exact ⟨_,.tail _ tail,slot⟩
    have upper : k ≤ n + F.width := by
      apply Nat.le_of_not_gt
      intro bad
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      rw [made.retired _ (by rw [h.size]; omega) lt] at hb
      cases hb
    exact ⟨_,.head _,Or.inl ⟨by rw [h.size] at old; exact Nat.le_of_not_gt old,upper⟩⟩

def Located (s : Scope) (name : String) (j : Nat) := s.names.lookup name = some (atSlot j)

theorem Context.lookup (h : Context F m s n ds) (nameAt : Located s name i) :
    m.lookup name = .ok (.loc (atSlot i)) := by
  unfold Located at nameAt
  simp [Memory.lookup,h.scopes,nameAt,Pure.pure,Except.pure]

theorem decay (h : Plain m i j) (positive : 0 < j)
    (lookup : Located (declare s id m.blocks.size) name i) (ty : arg.ty = .ptr .int) :
    Eval p (.cast arg "ArrayToPointerDecay" (.var use name)) (destination F m s id)
      (.ptr (atSlot i)) (destination F m s id) := by
  obtain ⟨b,hb,_,size,site⟩ := h.block
  have seen : (destination F m s id).blocks[i]? = some (some b) := by
    simp [destination,Array.getElem?_push,Nat.ne_of_lt h.bound,hb]
  unfold Located at lookup
  have binding : (destination F m s id).lookup name = .ok (.loc (atSlot i)) := by
    simp [Memory.lookup,destination,lookup,Pure.pure,Except.pure]
  refine Eval.cast (Eval.var binding) (by decide) ?_
  rw [ty]
  change (destination F m s id).address (.loc (atSlot i)) = _
  simp [Memory.address,Memory.element,Memory.storageAt,atSlot,h.nz,seen,size,positive,site,
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Plan.construct {cap : Info} (lookup : Located (declare s id n) name i)
    (selected : Select i ds (.data i (List.replicate j 0)) rest)
    (type : decl.ty = .record api.family.cls) (ptr : arg.ty = .ptr .int)
    (value : Theseus.literal cap z = .num j)
    (positive : 0 < j) (limit : j ≤ 2^30) (space : n + api.family.cost ≤ 2^31)
    (tail : Plan p api (schedule s id n) (n + api.family.cost)
      (.object ⟨id,n,i,j⟩ (api.family.init j)::rest) ss answer) :
    Plan p api s n ds (.seq [.decl ⟨id,.record api.family.cls,false⟩
      (.construct decl api.family.ctor [.cast arg "ArrayToPointerDecay" (.var use name),
        .lit cap z])]::ss) answer := by
  intro spec γ m ctx
  have h := ctx.perm selected.perm
  have plain : Plain m i j := by
    have hb : Plain m i (List.replicate j (0 : Int)).length := h.valid _ (.head _)
    simpa using hb
  have count : Eval p (.lit cap z) (destination api.family m s id)
      (.num j) (destination api.family m s id) := by rw [← value]; exact Eval.lit
  have action := spec.build ⟨id,n,i,j⟩ s m γ decl _ _ (code ss) [] h.scopes h.size type
    (decay (use := use) plain positive (by rw [h.size]; exact lookup) ptr) count
    (plain.range h.runtime) positive limit space
  have move := selected.get (F := api.family) (γ := γ)
  rw [Token,List.length_replicate] at move
  refine BIBase.Entails.trans (sep_mono_right move) ?_
  refine BIBase.Entails.trans ?_ (action [] (post answer)
    iprop(owner γ i .auto .int j ∗ Wallet api.family γ rest) ?_)
  · iintro ⟨W,⟨A,X⟩,F⟩
    iframe
  intro e out ev
  iintro ⟨W,⟨%facts,Q⟩,A,F⟩
  obtain ⟨rfl,rfl,made,live⟩ := facts
  simp only [resume,List.append_nil]
  iapply tail spec γ out (h.built made live)
  rw [Wallet,Token]
  iframe

end Theseus.Framework.Borrowed
