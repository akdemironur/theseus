import Theseus.Library.Mini.Replace
import Theseus.Library.Mini.RelocateSyntax
import Theseus.Library.Mini.TrackedAssign
import Theseus.Library.Mini.RelocateAPI
import Theseus.Logic.ManyRules

/-! At the boundary of each move the destination prefix agrees with
the original sequence. The complementary suffix remains in the source.
Both vectors retain their allocated roots and share one external plan. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

structure Pair (m : Memory) (s : Site) (q : State) (t : Site) (u : State) (b : Budget) : Prop where
  original : Ready m s q
  tmp : Ready m t u
  plan : PlanAt m q.plan b
  legal : b.Legal
  shared : u.plan = q.plan
  space : q.size ≤ u.cap
  apart : ∀ r, q.owns s r → ¬u.owns t r
  lookup : m.lookup "d30" = .ok (.loc t.loc)
  context : Context m s q

def counter (i : Nat) : Block := { Method.param .int (.num i) with localDecl := some "d31" }

structure Frame (m : Memory) (s : Site) (q : State) (t : Site) (u : State)
    (j i : Nat) (b : Budget) : Prop extends Pair m s q t u b where
  length : u.size = q.size
  cursor : m.lookup "d31" = .ok (.loc ⟨j,0⟩)
  slot : Slot m ⟨j,0⟩ (counter i) 0 .int .live (.num i)
  outside : ¬q.touches s j ∧ ¬u.touches t j
  receiver : ∃ a : Nat, m.lookup "this" = .ok (.loc ⟨a,0⟩) ∧ a ≠ 0 ∧ ¬q.touches s a ∧
    ¬u.touches t a ∧ j ≠ a ∧ m.blocks[a]? = some (some (Method.self cls s.loc))

structure Prefix (xs : List Int) (q u : State) (i : Nat) : Prop where
  source : q.contents.drop i = xs.drop i
  emptied : q.contents.take i = List.replicate i 0
  moved : u.contents.take i = xs.take i
  bound : i ≤ q.size
  length : xs.length = q.size

def writes (q u : State) (j k : Nat) := inside q.items k ∨ inside u.items k ∨ j = k

variable {p : Program} {m out : Memory} {q u v w : State} {s t : Site} {j i : Nat} {b : Budget}
  {x y : Item} {xs : List Int}

theorem Prefix.start (q u : State) : Prefix q.contents q u 0 :=
  ⟨rfl,rfl,rfl,Nat.zero_le _,by simp [State.contents,values,State.size]⟩

theorem take (hit : q.Borrow i x) (a : Int) :
    (q.replace i x a).contents.take (i+1) = q.contents.take i ++ [a] := by
  have lt : i < (q.items.map Item.value).length := by simpa using (show i < q.items.length from hit.within)
  simp only [State.replace,State.contents,values,List.map_set,List.take_add_one,
    List.take_set_of_le (Nat.le_refl _),List.getElem?_set,lt,↓reduceIte]
  rfl

theorem Prefix.step (h : Prefix xs q u i) (src : q.Borrow i x) (dst : u.Borrow i y) :
    Prefix xs (q.replace i x 0) (u.replace i y x.value) (i+1) := by
  have same := src.storage 0
  have head : xs[i]? = some x.value := by
    have eq := congrArg (fun l => l[0]?) h.source
    simp only [List.getElem?_drop,Nat.add_zero] at eq
    exact eq.symm.trans src.read
  refine ⟨?_,?_,?_,by rw [same.size];exact src.within,by rw [same.size,h.length]⟩
  · have next := congrArg (List.drop 1) h.source
    simpa only [State.replace,State.contents,values,List.map_set,List.drop_set_of_lt (Nat.lt_succ_self _),
      List.drop_drop] using next
  · rw [take src,h.emptied,List.replicate_succ']
  · rw [take dst,h.moved,List.take_add_one (l := xs),head]
    rfl

theorem Prefix.finish (h : Prefix xs q u i) (len : u.size = q.size) (done : i = q.size) :
    u.contents = xs ∧ q.contents = List.replicate i 0 := by
  have a : q.contents.length ≤ i := by simp [State.contents,values,done,State.size]
  have c : u.contents.length ≤ i := by rw [done,← len];simp [State.contents,values,State.size]
  have d : xs.length ≤ i := by rw [done,h.length]
  exact ⟨by simpa only [List.take_of_length_le c,List.take_of_length_le d] using h.moved,
    by simpa only [List.take_of_length_le a] using h.emptied⟩

theorem Frame.distinct (f : Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y)
    (k : Nat) (ky : y.owns k) (kx : x.owns k) : False :=
  f.apart _ (.inr (.inr ⟨x,src.mem,kx⟩)) (.inr (.inr ⟨y,dst.mem,ky⟩))

theorem Frame.plan_free (f : Frame m s q t u j i b) (k : Nat) (pl : q.plan.owns k) :
    ¬writes q u j k := by
  rintro (a|a|rfl)
  · exact f.original.layout.external _ (.inr (.inr a)) pl
  · exact f.tmp.layout.external _ (.inr (.inr a)) (f.shared.symm ▸ pl)
  exact f.outside.1 (.inr pl)

theorem Frame.guard_eval (f : Frame m s q t u j i b) :
    Eval p guard m (boolean (i < q.size)) m := by
  have eq : decide ((i : Int) < (q.size : Int)) = decide (i < q.size) := by simp
  rw [← eq]
  have idx : Eval p (Source.readVar "137:12" "d31") m (.num i) m :=
    eval_read (Eval.var f.cursor) f.slot (by intro h; cases h)
  exact Eval.binary idx ((f.context.inside f.original.vector).loadCount _) rfl rfl rfl rfl

end Theseus.Library.Mini.Relocate
