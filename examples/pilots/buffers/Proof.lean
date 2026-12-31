import Spec
import Theseus.Framework.RangeMode
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

namespace App
open Theseus Framework Framework.Buffer Logic Logic.Indexed

def selected := cpp_select% (definition program symbol)

-- The caller can choose two allocations or pass the same pointer twice.
theorem concrete {xs : List Int} {m : Memory} {i : Nat} (nz : i ≠ 0)
    (atBlock : m.blocks[i]? = some (some (Scalar.Witness.block xs))) :
    intArray m ⟨i,0⟩ xs := by
  exact ⟨nz,_,atBlock,rfl,rfl,by simp [Scalar.Witness.block]; omega,by
    intro j x h
    obtain ⟨b,_,hb,_,_,live,stored,_⟩ := Scalar.Witness.live xs _ _ h
    change some (some (Scalar.Witness.block xs)) = some (some b) at hb
    cases hb
    exact ⟨live,stored⟩⟩

theorem realizable (xs ys : List Int) (same : Bool) (h : allowed xs ys same) :
    ∃ m src dst stack, callReady m src dst xs ys same [0,1,2] stack [] := by
  let m : Memory := { blocks := #[none, some (Scalar.Witness.block xs),some (Scalar.Witness.block ys)],
                      scopes := [{owned := [1,2]}] }
  have source : intArray m ⟨1,0⟩ xs := concrete (by decide) rfl
  cases same with
  | true =>
    obtain rfl := h.2.2 rfl
    exact ⟨m,⟨1,0⟩,⟨1,0⟩,(arguments ⟨1,0⟩ ⟨1,0⟩ xs.length).reverse,
      rfl,source,source,rfl,by change 3 + 3 ≤ 2^31; decide,rfl⟩
  | false =>
    have dest : intArray m ⟨2,0⟩ ys := concrete (by decide) rfl
    exact ⟨m,⟨1,0⟩,⟨2,0⟩,(arguments ⟨1,0⟩ ⟨2,0⟩ xs.length).reverse,
      rfl,source,dest,Or.inl (by decide),by change 3 + 3 ≤ 2^31; decide,rfl⟩

-- Exactly the suffix [n, xs.length) has been written. All other map entries
-- in the destination block retain their original presence and value.
def Written (m s : Memory) (dst : Addr) (xs : List Int) (n : Nat) : Prop :=
  ∀ b, m.blocks[dst.block]? = some (some b) →
    ∃ cells, s.blocks[dst.block]? = some (some {b with cells}) ∧
      (∀ j, j < dst.index + n ∨ dst.index + xs.length ≤ j → cells[j]? = b.cells[j]?) ∧
      ∀ j x, n ≤ j → xs[j]? = some x → cells.getD (dst.index+j) b.fill = .num x

variable {m s cur : Memory} {src dst : Addr} {xs ys : List Int} {same : Bool}
  {n : Nat} {ρ : Env} {k : Code} {vs : Stack}

theorem Written.start (m : Memory) (dst : Addr) (xs : List Int) :
    Written m m dst xs xs.length := by
  intro b present
  refine ⟨_,present,fun _ _ => rfl,?_⟩
  intro j x ge h
  simp [List.getElem?_eq_none ge] at h

theorem Written.expose (written : Written m s dst xs n) (f : Frame m s cur dst 3 ρ) :
    Written m cur dst xs n := by
  intro b present
  rw [← f.same _ f.within]
  exact written b present

theorem Written.write (written : Written m s dst xs (n+1)) {b : Block}
    (present : s.blocks[dst.block]? = some (some b)) {x : Int} (read : xs[n]? = some x) :
    Written m (put s (advance dst n) b (.num x)) dst xs n := by
  intro orig old
  obtain ⟨cells,now,away,done⟩ := written _ old
  cases Option.some.inj (Option.some.inj (present.symm.trans now))
  have bound := (Array.getElem?_eq_some_iff.mp present).choose
  have lt := (List.getElem?_eq_some_iff.mp read).choose
  refine ⟨cells.insert (dst.index+n) (.num x),by simp [put,advance,bound],?_,?_⟩
  · intro j outside
    have ne : dst.index+n ≠ j := by omega
    simp [Std.TreeMap.getElem?_insert,ne,away j (by omega)]
  · intro j y le hit
    rcases Nat.eq_or_lt_of_le le with rfl | gt
    · cases Option.some.inj (read.symm.trans hit)
      simp
    · simp [Std.TreeMap.getD_insert,show n ≠ j by omega,done j y gt hit]

-- Recover a view, allowing any prefix whose cells are outside the copied
-- suffix. This works for a second allocation and for two pointers into one.
theorem Written.keep (w : Written m s dst xs n) (f : Frame m s cur dst 3 ρ)
    {a : Addr} {zs : List Int} (arr : intArray m a zs) (count : Nat)
    (apart : ∀ j, j < count → a.block = dst.block →
      a.index + j < dst.index + n ∨ dst.index + xs.length ≤ a.index + j) :
    ∃ b, cur.blocks[a.block]? = some (some b) ∧ b.ty = some .int ∧
      b.elements = none ∧ a.index + zs.length ≤ b.size ∧
      ∀ j x, j < count → zs[j]? = some x → Memory.cellPhase b (a.index + j) = .live ∧
        b.cells.getD (a.index + j) b.fill = .num x := by
  obtain ⟨_,b,present,ty,scalar,size,cells⟩ := arr
  by_cases eq : a.block = dst.block
  · rw [eq] at present ⊢
    obtain ⟨_,now,away,_⟩ := w.expose f _ present
    refine ⟨_,now,ty,scalar,size,?_⟩
    intro j x lt hit
    obtain ⟨live,stored⟩ := cells j x hit
    refine ⟨live,?_⟩
    rw [Std.TreeMap.getD_eq_getD_getElem?] at stored ⊢
    exact (congrArg (·.getD b.fill) (away _ (apart j lt eq))).trans stored
  · have lt := (Array.getElem?_eq_some_iff.mp present).choose
    exact ⟨_,(f.other _ lt eq).trans present,ty,scalar,size,fun j x _ => cells j x⟩

theorem Written.atIndex (w : Written m s dst xs (n+1)) (f : Frame m s cur dst 3 ρ)
    {a : Addr} {zs : List Int} (arr : intArray m a zs) {x : Int} (hit : zs[n]? = some x)
    (apart : ∀ j, j < n+1 → a.block = dst.block →
      a.index + j < dst.index + (n+1) ∨ dst.index + xs.length ≤ a.index + j) :
    ∃ b, Slot cur (advance a n) b b.generation .int .live (.num x) ∧ b.elements = none := by
  obtain ⟨b,present,ty,scalar,size,cells⟩ := w.keep f arr _ apart
  obtain ⟨live,stored⟩ := cells _ _ (Nat.lt_succ_self _) hit
  have := (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨b,⟨arr.1,present,by simp only [advance]; omega,ty,rfl,live,stored,trivial,f.runtimeNow⟩,
    scalar⟩

theorem Written.effects (w : Written m s dst xs 0) (f : Frame m s cur dst 3 [])
    (valid : allowed xs ys same) (pair : compatible src dst xs.length same)
    (source : intArray m src xs) (dest : intArray m dst ys) :
    App.effects src dst xs m .unit cur := by
  have finish : intArray cur dst xs := by
    obtain ⟨nz,b,present,ty,scalar,size,live⟩ := dest
    obtain ⟨_,now,_,done⟩ := w.expose f _ present
    refine ⟨nz,_,now,ty,scalar,valid.1.symm ▸ size,?_⟩
    intro j x hit
    have lt := (List.getElem?_eq_some_iff.mp hit).choose
    have h : j < ys.length := valid.1 ▸ lt
    exact ⟨(live j _ (List.getElem?_eq_getElem h)).1,done j x (by omega) hit⟩
  refine ⟨rfl,finish,?_,f.visible.scopes,f.visible.size,f.visible.other,f.visible.retired,?_⟩
  · unfold compatible at pair
    split at pair
    · exact pair.symm ▸ finish
    · obtain ⟨b,present,ty,scalar,size,cells⟩ := w.keep f source xs.length
        (fun j lt eq => by omega)
      exact ⟨source.1,_,present,ty,scalar,size,
        fun j x h => cells j x (List.getElem?_eq_some_iff.mp h).choose h⟩
  · intro b present
    obtain ⟨cells,now,away,_⟩ := w.expose f b present
    exact ⟨cells,now,away⟩

-- Extract the actual translated test and commands. At the call site the
-- whole statement must be definitionally equal to this block and loop.
def parts : Expr × Stmt × Stmt :=
  match selected.fn.body with
  | .block [.loop test (.block [dec,copy]) .skip true] => (test,dec,copy)
  | _ => default

def iteration : Stmt := .block [parts.2.1,parts.2.2]

def actual (src dst : Addr) (n : Nat) : List Scalar.Arg :=
  [.ptr "d0" dst,.ptr "d1" src,.int "d2" n]

def locals (src dst : Addr) (n : Nat) : Env := [] :: Scalar.env (actual src dst n)

theorem test (f : Frame m s cur dst 3 (locals src dst n)) :
    Eval program parts.1 cur (boolean (decide (0 < n))) cur := by
  have r : Read program ⟨m,dst,fun _ _ => True⟩ (locals src dst n) [] parts.1
      (boolean (decide (0 < n))) := by
    repeat' first | cpp_range_read_step | cpp_range_pure
  exact r _ _ _ f trivial

theorem decrement (f : Frame m s cur dst 3 ([] :: locals src dst (n+1)))
    (bound : n < 2147483647) :
    ∃ mid, Exec program parts.2.1 cur mid ∧ Frame m s mid dst 3 ([] :: locals src dst n) := by
  have ok : Fits ((↑(n+1) : Int)-1) := by unfold Fits; omega
  have hit : resolve ([] :: locals src dst (n+1)) "d2" =
      some ⟨"d2",2,.int,some (.num (n+1 : Nat)),true⟩ := rfl
  have act : ∃ mid, Exec program parts.2.1 cur mid ∧
      Frame m s mid dst 3 (assign ([] :: locals src dst (n+1)) 2 (.num ((↑(n+1) : Int)-1))) := by
    apply f.modify hit rfl rfl
    intro loc slot
    apply Exec.discard
    exact Eval.dec (post := false) loc rfl slot.modifiable (slot.load (by intro h; cases h))
      ok (slot.write _)
  rw [show (↑(n+1) : Int)-1 = n by omega] at act
  exact act

theorem binding (f : Frame m s cur dst 3 ρ) {id : String} {d : Binding} {v : Value}
    {i h : Info} (hit : resolve ρ id = some d) (has : d.val = some v)
    (typed : Shape d.ty v) (ok : v ≠ .uninit) :
    Eval program (.cast i "LValueToRValue" (.var h id)) cur v cur :=
  eval_read (Eval.var (f.lookup hit)) (f.slot hit has typed) ok

theorem transfer (f : Frame m s cur dst 3 ([] :: locals src dst n)) {b c : Block} {x y : Int}
    (read : Slot cur (advance src n) b b.generation .int .live (.num x))
    (srcScalar : b.elements = none)
    (write : Slot cur (advance dst n) c c.generation .int .live (.num y))
    (dstScalar : c.elements = none) :
    Exec program parts.2.2 cur (put cur (advance dst n) c (.num x)) := by
  apply Exec.discard
  apply eval_assign _ _ write
  · refine eval_read (eval_subscript ?_ ?_ read srcScalar) read (by intro h; cases h)
    · exact binding f rfl rfl trivial (by intro h; cases h)
    · exact binding f rfl rfl trivial (by intro h; cases h)
  · refine eval_subscript ?_ ?_ write dstScalar
    · exact binding f rfl rfl trivial (by intro h; cases h)
    · exact binding f rfl rfl trivial (by intro h; cases h)

theorem body (valid : allowed xs ys same) (pair : compatible src dst xs.length same)
    (source : intArray m src xs) (dest : intArray m dst ys)
    (w : Written m s dst xs (n+1)) (f : Frame m s cur dst 3 (locals src dst (n+1)))
    (lt : n < xs.length) :
    ∃ store mid, Written m store dst xs n ∧ Frame m store mid dst 3 (locals src dst n) ∧
      Exec program iteration cur mid := by
  have bound := valid.2.1
  have length := valid.1
  obtain ⟨_,dec,g⟩ := decrement f.enter (by omega)
  have read := List.getElem?_eq_getElem lt
  have hit := List.getElem?_eq_getElem (show n < ys.length by omega)
  obtain ⟨_,d,scalar⟩ := w.atIndex g dest hit (by intros; omega)
  obtain ⟨_,a,plain⟩ := w.atIndex g source read (by
    intro j hj eq
    unfold compatible at pair
    split at pair
    · subst src; omega
    · omega)
  have action := transfer g a plain d scalar
  have h := g.write d.present n xs[n]
  refine ⟨_,_,w.write ((g.same _ g.within).trans d.present) read,h.leave,?_⟩
  intro k vs
  exact Arguments.block.trans ((dec _ _).trans ((action _ _).trans (To.leave h.noDtor)))

-- Descending n is both the next prefix length and the termination measure.
theorem loop (valid : allowed xs ys same) (pair : compatible src dst xs.length same)
    (source : intArray m src xs) (dest : intArray m dst ys)
    (w : Written m s dst xs n) (f : Frame m s cur dst 3 (locals src dst n))
    (le : n ≤ xs.length) :
    ∃ store mid, Written m store dst xs 0 ∧ Frame m store mid dst 3 (locals src dst 0) ∧
      To program (.live (loopTest parts.1 iteration .skip ++ k) vs cur) (.live k vs mid) := by
  induction n generalizing s cur with
  | zero =>
    exact ⟨s,cur,w,f,(test f _ _).trans (To.choose (b := false) rfl)⟩
  | succ n ih =>
    obtain ⟨_,mid,w',f',step⟩ := body valid pair source dest w f le
    obtain ⟨_,_,done,g,rest⟩ := ih w' f' (by omega)
    refine ⟨_,_,done,g,(test f _ _).trans ?_⟩
    refine (To.choose (b := true) rfl).trans ((step _ _).trans ?_)
    refine To.step (u := .live (.exec .skip :: (loopTest parts.1 iteration .skip ++ k)) vs mid)
      rfl rfl ?_
    exact (Exec.skip _ _).trans rest

theorem result : Claim program := by
  refine ⟨⟨[2],[0],false,by unfold allowed; decide⟩,realizable,?_⟩
  intro m src dst xs ys same i k vs order stack valid ready
  obtain ⟨runtime,source,dest,pair,room,gathered⟩ := ready
  have within := (Array.getElem?_eq_some_iff.mp dest.2.choose_spec.1).choose
  obtain ⟨_,f,entry⟩ := Scalar.invoke (k := k) (info := i) (stack := stack) (order := order)
      (vs := vs) selected (actual src dst xs.length) rfl (ty := .void) rfl (by decide)
      (by exact of_decide_eq_true rfl) (Frame.empty runtime within) room gathered
  let tail := Instr.leave :: Instr.endCall symbol .void :: k
  obtain ⟨_,_,done,g,path⟩ := loop (k := tail) (vs := vs) valid pair source dest
    (Written.start m dst xs) f.enter (Nat.le_refl _)
  refine ⟨_,done.effects g.leave.leave valid pair source dest,To.sound ?_⟩
  refine entry.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (loopTest parts.1 iteration .skip ++ tail) vs _) rfl rfl ?_
  exact path.trans ((To.leave g.noDtor).trans (Buffer.leave g.leave (by decide) false))

-- Exclusions are domain checks, separate from the mutant's bad execution.
theorem conflicting : ¬ allowed [2] [0] true := by unfold allowed; decide

theorem partialOverlap : ¬ compatible ⟨1,0⟩ ⟨1,1⟩ 2 false := by unfold compatible; decide

theorem disjointInOneBlock : compatible ⟨1,1⟩ ⟨1,3⟩ 2 false := by unfold compatible; decide

theorem identical : allowed [2,1] [2,1] true ∧ compatible ⟨1,1⟩ ⟨1,1⟩ 2 true := by
  unfold allowed compatible
  decide

end App
