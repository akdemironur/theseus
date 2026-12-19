import Theseus.Library.Reverse.Call
import Theseus.Logic.IndexedLoop
import Theseus.Logic.SliceExchange

/-! Open all-schedules proof of the translated algorithm. The machine runs
in the full store, including parameters, locals and dead temporaries.
The authority tracks just the caller's prefix. Agreement below its
original size is re-established after every exchange. -/
noncomputable section
namespace Theseus.Library.Reverse
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {s : Source} {p : Program} {a : Addr} {g : Nat} {γ : GName}
  {m cur store : Memory} {xs ys : List Int} {R : Assertion} {i n : Nat}
  {bi bn b : Block} {k : Code} {vs : Stack} {hist : Word} {post : Post}

private structure Agreement (m store cur : Memory) : Prop where
  size : store.blocks.size = m.blocks.size
  same : ∀ j, j < m.blocks.size → store.blocks[j]? = cur.blocks[j]?

private theorem Agreement.step (agree : Agreement m store cur)
    (f : Frame s m cur a i) (h : At s cur (vars m a) i n bi bn)
    (old : cur.blocks[a.block]? = some (some b)) (x y : Int) :
    Agreement m (exchange store a b i (n-1) x y) (after cur (vars m a) i n bi bn b x y) := by
  refine ⟨by simp [exchange,put,agree.size],?_⟩
  intro j lt
  by_cases ne : a.block = j
  · subst j
    have bound : a.block < store.blocks.size := by rw [agree.size]; exact lt
    refine Eq.trans ?_ (after_base old h).symm
    simp [exchange,put,advance,bound,swapped,written,Vars.loc,vars]
  · have := f.size
    refine Eq.trans ?_ (after_other (by omega) (by simp [vars]; omega)
      (by simp [vars]; omega) ne).symm
    simpa [exchange,put,advance,ne] using agree.same j lt

private inductive Head (s : Source) (γ : GName) (m : Memory) (a : Addr)
    (g : Nat) (xs : List Int) (R : Assertion) : Nat → Memory → Assertion → Prop where
  | mk {cur store : Memory} {ys : List Int} {i n : Nat} {bi bn : Block}
      (inv : Invariant xs ys i n) (f : Frame s m cur a i)
      (h : At s cur (vars m a) i n bi bn) (agree : Agreement m store cur) :
      Head s γ m a g xs R (variant i n) cur iprop((heap γ store ∗ slice γ a g ys) ∗ R)

private theorem finish (ok : s.Valid) (r : Range m a xs.length)
    (inv : Invariant xs ys i n) (f : Frame s m cur a i) (agree : Agreement m store cur)
    (done : variant i n = 0)
    (next : ∀ out, Restored m out a xs.length →
      (heap γ out ∗ slice γ a g xs.reverse) ∗ R ⊢ wp p (.live k (.unit :: vs) out) hist post) :
    (heap γ store ∗ slice γ a g ys) ∗ R ⊢
      wp p (.live (.leave :: .endCall s.fn .void :: k) vs cur) hist post := by
  have bounds := inv.bounds
  rw [inv.exit done]
  rw [show i = xs.length / 2 by omega] at f
  obtain ⟨path,restore,preserved⟩ := f.exit (p := p) (k := k) (vs := vs) ok
  apply To.wp path
  have auth : heap γ store ⊢ heap γ cur.leave.leave := by
    apply heap.transport
    · intro j b hb
      have lt := (Array.getElem?_eq_some_iff.mp hb).choose
      rw [agree.size] at lt
      rw [preserved j lt, ← agree.same j lt,hb]
    · simpa [Memory.constantFloor,restore.scopes] using r.runtime
  iintro ⟨⟨W,H⟩,F⟩
  ihave W := auth $$ W
  iapply next _ restore $$ [$W $H $F]

private theorem iteration (r : Range m a xs.length) (limit : xs.length ≤ 2147483647)
    (room : m.blocks.size + cost xs.length ≤ 2^31)
    (inv : Invariant xs ys i n) (f : Frame s m cur a i)
    (h : At s cur (vars m a) i n bi bn) (agree : Agreement m store cur)
    {rank : Nat} (active : variant i n = rank+1)
    (next : ∀ out H, Head s γ m a g xs R rank out H →
      H ⊢ wp p (.live (loopTest s.test s.body .skip ++ k) vs out) hist post) :
    (heap γ store ∗ slice γ a g ys) ∗ R ⊢
      wp p (.live (loopBody s.test s.body .skip ++ k) vs cur) hist post := by
  have pos : 0 < variant i n := by omega
  obtain ⟨lt,_,smaller,x,y,hx,hy,inv'⟩ := inv.step pos
  have current := f.range r
  obtain ⟨b,old,_,el,_⟩ := current.allocated
  have block := (agree.same _ f.within).trans old
  apply Indexed.inspect (slice.atBlock hx block)
  intro left
  apply Indexed.inspect (slice.atBlock hy block)
  intro right
  have enough : cur.blocks.size < 2^31 := by
    unfold cost at room
    have := f.size
    have := inv.bounds
    omega
  apply wp_iteration (exec_body h enough inv limit pos
    (left.transport (agree.same _ f.within).symm current.runtime)
    (right.transport (agree.same _ f.within).symm current.runtime) el)
  refine BIBase.Entails.trans ?_ wp_update
  rw [show rank = variant (i+1) (n-1) by omega] at next
  have rest := next _ _ (.mk inv' (f.step h old x y) (h.after b x y) (agree.step f h old x y))
  iintro ⟨H,F⟩
  imod slice.exchange hx hy (Nat.ne_of_lt lt) left right $$ H with H
  imodintro
  iapply rest $$ [$H $F]

theorem implementation (defn : s.Matches p) (ok : s.Valid) : Spec p s.fn := by
  intro γ m a g xs info arg len data count r limit room k vs hist post R next
  apply wp_call2 data count
  intro order args hd
  apply To.wp (invoke_to_loop defn ok r room hd)
  suffices (heap γ m ∗ slice γ a g xs) ∗ R ⊢
      wp p (.live (.exec s.loop :: .leave :: .endCall s.fn .void :: k) vs
        (atLoop s m a xs.length)) hist post by
    iintro ⟨W,H,F⟩
    iapply this $$ [$W $H $F]
  refine wp_while (Head s γ m a g xs R) ?_ ?_ ?_
    (.mk (Invariant.start xs) (atLoop_frame r) (atLoop_at r ok)
      ⟨rfl,fun j lt => (atLoop_preserves j lt).symm⟩)
  · rintro _ _ _ ⟨inv,_,h,_⟩
    exact h.test inv limit
  · intro cur H state
    generalize eq : 0 = rank at state
    cases state with
    | mk inv f _ agree =>
      apply finish ok r inv f agree eq.symm
      intro out restore
      have continuation := next (.value .unit) out []
      simp only [List.append_nil,resume] at continuation
      iintro ⟨⟨W,H⟩,F⟩
      iapply continuation
      iframe
      ipureintro
      exact ⟨trivial,trivial,restore⟩
  · intro rank cur H state ih
    generalize eq : rank+1 = n at state
    cases state with
    | mk inv f h agree => exact iteration r limit room inv f h agree eq.symm ih

end Theseus.Library.Reverse
