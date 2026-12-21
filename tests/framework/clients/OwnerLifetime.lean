import OwnerClient
import Theseus.Logic.ReturnRules

/-! The handoff from a constructor pair to an open caller, and from a
    returned integer to cleanup. Coverage concerns the concrete store.
    It does not follow from possession of two tickets. -/
noncomputable section
namespace Owner.Client
open Theseus Theseus.Logic Theseus.Library Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m mid out : Memory} {s d : Unique.Site} {V : View} {a : Names}
  {p : Program} {j u cost : Nat} {x y : Int} {γ : GName} {post : Logic.Post}

def Covers (m : Memory) (s d : Unique.Site) (extra : Nat → Prop) :=
  ∀ j b, m.blocks[j]? = some (some b) → s.ownsBlock j ∨ d.ownsBlock j ∨ extra j

namespace Covers
variable {P Q : Nat → Prop}
theorem changed (h : Covers m s d P) (step : Changes m out cost Q) : Covers out s d P := by
  intro j b alive
  have lt := (Array.getElem?_eq_some_iff.mp alive).choose
  have ne : out.blocks[j]? ≠ some none := by simp [alive]
  have old := Nat.lt_of_not_ge (fun ge => ne (step.retired _ ge lt))
  have before := Array.getElem?_eq_getElem old
  cases eq : m.blocks[j] with
  | none => exact False.elim (ne (step.dead j (by rw [before,eq])))
  | some b => exact h _ b (by rw [before,eq])

theorem reset (h : Covers m s d P) (step : Unique.Post m out cost (· = d.member) (some u))
    (keep : ∀ j, P j → j ≠ u → Q j) : Covers out s d Q := by
  intro j b alive
  have lt := (Array.getElem?_eq_some_iff.mp alive).choose
  have ne : out.blocks[j]? ≠ some none := by simp [alive]
  have old := Nat.lt_of_not_ge (fun ge => ne (step.retired _ ge lt))
  have away : j ≠ u := by rintro rfl; exact ne (step.freed _ rfl)
  by_cases member : j = d.member
  · exact .inr (.inl (.inr member))
  have prior := (step.other j old member (fun eq => away (Option.some.inj eq.symm))).symm.trans alive
  exact (h j b prior).imp id (fun right => right.imp id (fun other => keep _ other away))

theorem fresh (h : Covers m s d (· = j)) (x : Int) :
    Covers (Dynamic.install m (Dynamic.scalar x)) s d (fun i => i = j ∨ i = m.blocks.size) := by
  intro i b alive
  by_cases atNew : i = m.blocks.size
  · exact .inr (.inr (.inr atNew))
  simp [Dynamic.install,Array.getElem?_push,atNew] at alive
  exact (h _ _ alive).imp id (fun right => right.imp id Or.inl)
end Covers

def scope (a : Names) (s d : Unique.Site) : Scope :=
  { names := [(d.id,d.loc),(s.id,s.loc)], owned := [d.root,s.root],
    exits := [(a.destroy,.loc d.loc),(a.destroy,.loc s.loc)] }

structure Active (V : View) : Prop where
  root : ∀ {m s q}, V.supports m s q → ∃ b, m.blocks[s.root]? = some (some b) ∧ b.phase = .live
  apart : ∀ {m s d q r i}, V.supports m s q → V.supports m d r → s.root ≠ d.root →
    s.ownsBlock i → ¬(d.ownsBlock i ∨ r = some i)
  nz : ∀ {m s q}, V.supports m s q → s.member ≠ 0

structure Use (p : Program) (a : Names) (V : View) : Prop extends Ops p a V, Active V where
  reset : Reset p a.reset a.destroy V
  destroy : Destroy p a.destroy V

def ending : Code := [.jump .ret,.endCall "main" .int]
def tail : Code := [.leave,.endCall "main" .int]
def disposed (a : Names) (s d : Unique.Site) : Word :=
  [.entered ⟨d.loc,0,a.destroy⟩,.entered ⟨s.loc,0,a.destroy⟩]
def Reclaimed (m : Memory) := ∀ (j : Nat) b, m.blocks[j]? ≠ some (some b)
def Finish (p : Program) (γ : GName) (x : Int) (size : Nat) (events : Word) (post : Logic.Post) :=
  ∀ out : Memory, out.scopes = [{}] → out.blocks.size = size → Reclaimed out →
    iprop(heap γ out ⊢ wp p (.live ending [.num x] out) events post)

def Complete (p : Program) (x : Int) (size : Nat) (events : Word) :=
  ∀ γ post, Finish p γ x size events post →
    iprop(initialWorld γ (initial p) ⊢ wp p (initial p) [] post)

theorem Complete.verified {events : Word} (run : Complete p x cost events) :
    VerifiedMain p (· = x) (fun _ => False) := by
  intro γ
  apply run
  intro out scopes _ _
  have empty : out.actions = [] := by simp [Memory.actions,scopes,Memory.interleaveExits]
  apply (Arguments.mainReturn empty).wp
  apply wp_end
  iintro _
  unfold results
  ipureintro
  rfl

private theorem queued (ops : Active V) (src : V.supports m s none) (dst : V.supports m d (some j))
    (sc : m.scopes = [scope a s d,{}]) :
    To p (.live (.jump .ret :: tail) [.num x] m)
      (.live (.destroy a.destroy (.loc d.loc) :: .destroy a.destroy (.loc s.loc) ::
        .expire :: ending) [.num x] m) := by
  obtain ⟨_,l,left⟩ := ops.root src
  obtain ⟨_,r,right⟩ := ops.root dst
  have eq (t : Unique.Site) : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change ((t.root == t.root) && true) = true
    simp
  have actions : m.actions = [(a.destroy,.loc d.loc),(a.destroy,.loc s.loc)] := by
    simp only [Memory.actions,sc,scope,show s.loc.block = s.root by rfl,
      show d.loc.block = d.root by rfl,l,r,Option.join,Option.bind,id,Option.any,left,right,List.filter_cons,List.filter_nil]
    change Memory.interleaveExits [d.root,s.root]
      [(a.destroy,.loc d.loc),(a.destroy,.loc s.loc)] = _
    simp only [Memory.interleaveExits,eq,↓reduceIte]
  refine To.step (u := .live (.leave :: ending) [.num x] m) rfl rfl (Segment.one ?_ rfl)
  change [State.live (cleanupCode m ++ ending) _ _] = _
  rw [cleanupCode,actions]
  rfl

private theorem survives {q : Unique.Point} {b : Block} {i : Nat}
    (gone : Unique.Destroyed s q m out) (alive : out.blocks[i]? = some (some b)) :
    m.blocks[i]? = some (some b) ∧ ¬(s.ownsBlock i ∨ q = some i) := by
  have lt := (Array.getElem?_eq_some_iff.mp alive).choose
  have outside : ¬(s.ownsBlock i ∨ q = some i) :=
    fun hit => by have dead := gone.expired _ hit; rw [alive] at dead; cases dead
  have before : i < m.blocks.size := by
    have ne : i ≠ m.blocks.size := by rintro rfl; rw [gone.retired] at alive; cases alive
    rw [gone.size] at lt
    omega
  exact ⟨(gone.other _ before outside).symm.trans alive,outside⟩

private theorem empty (cover : Covers m s d (· = j))
    (first : Unique.Destroyed d (some j) m mid) (last : Unique.Destroyed s none mid out) :
    Reclaimed out := by
  intro i b live
  obtain ⟨survivor,other⟩ := survives last live
  obtain ⟨prior,apart⟩ := survives first survivor
  rcases cover i b prior with w | w | rfl
  · exact other (.inl w)
  · exact apart (.inl w)
  · exact apart (.inr rfl)

private theorem expire (sc : out.scopes = [scope a s d,{}]) (free : Reclaimed out) :
    out.leave = {out with scopes := [{}]} := by
  have gone (i : Nat) : out.blocks[i]? = none ∨ out.blocks[i]? = some none := by
    cases h : out.blocks[i]? with
    | none => exact .inl rfl
    | some v => cases v with
      | none => exact .inr rfl
      | some b => exact False.elim (free _ b h)
  have same (i : Nat) : Memory.retire out.blocks.size out.blocks i = out.blocks := by
    cases out.blocks.size
    · rfl
    · rcases gone i with h|h <;> simp [Memory.retire,h]
  rcases gone d.root with hd|hd <;> rcases gone s.root with hs|hs <;>
    simp only [Memory.leave,sc,scope,List.foldl_cons,List.foldl_nil,hd,hs,Memory.expire,same]

theorem close {hist : Word}
    (ops : Use p a V) (ne : s.root ≠ d.root) (sc : m.scopes = [scope a s d,{}])
    (src : V.supports m s none) (dst : V.supports m d (some j))
    (cover : Covers m s d (· = j)) (room : m.blocks.size + 2 ≤ 2^31)
    (finish : Finish p γ x (m.blocks.size + 2) (hist ++ disposed a s d) post) :
    heap γ m ∗ V.own γ s none ∗ V.own γ d (some (j,x)) ⊢
      wp p (.live (.jump .ret :: tail) [.num x] m) hist post := by
  apply (queued ops.toActive src dst sc).wp
  let code := Instr.destroy a.destroy (.loc s.loc) :: .expire :: ending
  have begin := ops.destroy γ m d (some (j,x)) code [.num x] dst (by omega)
  refine BIBase.Entails.trans ?_ ((begin.frame (V.own γ s none)).use ?_)
  · iintro ⟨W,S,D⟩
    iframe
  intro e mid ev
  iintro ⟨W,%facts,S⟩
  obtain ⟨rfl,rfl,first⟩ := facts
  have safe : V.supports mid s none := by
    apply ops.frame src
    intro i lt mem
    apply first.other _ lt
    rcases mem with own|bad
    · exact ops.apart src dst ne own
    · contradiction
  have size := first.size
  have last := ops.destroy γ mid s none (.expire :: ending) [.num x] safe (by omega)
  simp only [resume,code]
  iapply last.use (fun e out ev => by
    iintro ⟨W,%facts⟩
    obtain ⟨rfl,rfl,second⟩ := facts
    have dead := empty cover first second
    have leave := expire (second.scopes.trans (first.scopes.trans sc)) dead
    have path : To p (.live (.expire :: ending) [.num x] out)
        (.live ending [.num x] {out with scopes := [{}]}) := by
      rw [← leave]
      exact Segment.one rfl rfl
    simp only [resume,List.append_assoc]
    have final := finish {out with scopes := [{}]} rfl
      (by simp only [second.size,size,Nat.add_assoc]) dead
    have keep : heap γ out ⊢ heap γ {out with scopes := [{}]} :=
      heap.transport (fun _ _ h => h) rfl
    simp only [disposed,List.cons_append,List.nil_append] at final ⊢
    iapply path.wp (keep.trans final) $$ W) $$ [$W $S]

/-- The declarations alone reach this store. A new inventory for the
    initially empty world supplies both owners and their exact assets. -/
structure Start (p : Program) (a : Names) (V : View) (s d : Unique.Site)
    (m : Memory) (j : Nat) (x : Int) (y : Unique.Holding) (code : Code) : Prop where
  empty : ∃ k vs, initial p = .live k vs {}
  path : To p (initial p) (.live code [] m)
  issue : ∀ γ, iprop(heap γ {} ⊢ |==>
    (heap γ m ∗ V.own γ s (some (j,x)) ∗ V.own γ d y))
  ne : s.root ≠ d.root
  left : localAt m s
  right : localAt m d
  src : V.supports m s (some j)
  dst : V.supports m d (Unique.targetOf y)
  zero : m.blocks[0]? = some none
  sc : m.scopes = [scope a s d,{}]
  cover : Covers m s d (fun i => i = j ∨ Unique.targetOf y = some i)

theorem Start.run {code : Code} {r : Unique.Holding}
    (h : Start p a V s d m j x r code)
    (after : heap γ m ∗ V.own γ s (some (j,x)) ∗ V.own γ d r ⊢ wp p (.live code [] m) [] post) :
    initialWorld γ (initial p) ⊢ wp p (initial p) [] post := by
  apply h.path.wp
  obtain ⟨_,_,entry⟩ := h.empty
  have before : initialWorld γ (initial p) ⊢ heap γ {} := by rw [entry]; exact of_scalar
  refine before.trans (BIBase.Entails.trans ?_ wp_update)
  iintro W
  imod h.issue γ $$ W with X
  imodintro
  iapply after $$ X

theorem transferMain (ops : Use p a V) (plan : Plan) (yes : plan.transfer.yes = true)
    (h : Start p a V s d m j x none (plan.code a s.id d.id tail))
    (room : m.blocks.size + 5 ≤ 2^31) :
    Complete p x (m.blocks.size + 5) (disposed a s d) := by
  intro γ post finish
  apply h.run
  refine (consume (γ := γ) (n := x) (k := tail) (vs := []) ops.toOps plan yes h.ne h.left
    h.right h.src h.dst h.zero (fun _ _ => rfl) (by omega)).use ?_
  intro e out ev
  unfold received
  iintro ⟨W,⟨%facts,S,D⟩⟩
  obtain ⟨rfl,rfl,l,r,effect⟩ := facts
  have cover := h.cover.changed effect
  simp only [Unique.targetOf,Option.map_none,reduceCtorEq,or_false] at cover
  have leave := close (hist := []) (γ := γ) (x := x) (post := post)
    ops h.ne (effect.scopes.trans h.sc) l r cover (by rw [effect.size]; omega)
    (by rw [effect.size]; exact finish)
  simp only [resume,List.nil_append]
  iapply leave $$ [$W $S $D]

#print axioms close
#print axioms transferMain
#print axioms Complete.verified

end Owner.Client
