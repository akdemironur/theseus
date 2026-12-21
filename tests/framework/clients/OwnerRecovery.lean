import OwnerLifetime

/-! An occupied receiver forces refusal. Clear it via the local owner's
    destructor, retry, replace with a fresh integer and return the value
    through a scoped borrow. The nested entry precedes both final calls. -/
noncomputable section
namespace Owner.Client.Recovery
open Theseus Theseus.Logic Theseus.Library Theseus.Logic.Indexed Iris Iris.BI
open Unique.Caller (info null allocate lit)
local bi (IProp CppGF)

variable {p : Program} {a : Names} {V : View} {s d : Unique.Site}
  {k : Code} {vs : Stack} {γ : GName} {post : Logic.Post}
  {m out : Memory} {j u : Nat} {x y n : Int} {q : Unique.Holding}

structure Call where
  start : String
  arg : String

def Call.expr (c : Call) (a : Names) (id : String) (arg : Expr) :=
  Expr.call (info .void c.start) a.reset [receiver id c.start false,arg]
def Call.clear (c : Call) (a : Names) (id : String) :=
  Stmt.eval (c.expr a id (null c.arg))
def Call.put (c : Call) (a : Names) (id pos : String) (n : Int) :=
  Stmt.eval (c.expr a id (allocate c.arg pos n))

def replaced (V : View) (a : Names) (γ : GName) (m : Memory) (d : Unique.Site)
    (q r : Unique.Holding) (z : Exit) : Ensures :=
  fun e out ev => iprop(⌜e = z ∧ ev = resetEvents a.destroy m r ∧
    V.supports out d (Unique.targetOf r) ∧
    Unique.Post m out (resetCost r) (· = d.member) (Unique.targetOf q)⌝ ∗ V.own γ d r)

private theorem discard {e : Expr} {r : Unique.Holding}
    (run : Rule γ p (.live (.eval e :: .drop :: k) vs m) m (V.own γ d q)
      (.drop :: k) vs (replaced V a γ out d q r (.value .unit))) :
    Rule γ p (.live (.exec (.eval e) :: k) vs m) m (V.own γ d q) k vs
      (replaced V a γ out d q r .fall) := by
  intro hist post frame next
  have begin : To p (.live (.exec (.eval e) :: k) vs m)
      (.live (.eval e :: .drop :: k) vs m) := Segment.one rfl rfl
  apply begin.wp
  refine run hist post frame ?_
  intro exit mid ev
  unfold replaced
  iintro ⟨W,⟨%facts,H⟩,F⟩
  obtain ⟨rfl,rfl,live,change⟩ := facts
  have drop : To p (.live (.drop :: k) (.unit :: vs) mid) (.live k vs mid) :=
    Segment.one rfl rfl
  have done := next .fall mid (resetEvents a.destroy out r)
  simp only [resume,replaced] at done
  simp only [resume]
  iapply drop.wp done
  iframe W H F
  ipureintro
  exact ⟨trivial,trivial,live,change⟩

theorem clear (ops : Use p a V) (c : Call) (live : V.supports m d (Unique.targetOf q))
    (name : localAt m d) (ordinary : Object.Ordinary k) (room : m.blocks.size + 7 ≤ 2^31) :
    Rule γ p (.live (.exec (c.clear a d.id) :: k) vs m) m (V.own γ d q) k vs
      (replaced V a γ m d q none .fall) := by
  apply discard
  have invoke := ops.reset γ m d q none (.drop :: k) vs live trivial
    (fun h => (h rfl).elim) ordinary room
  refine (invoke.unary (i := info .void c.start)
    (recv (pos := c.start) ops.toLaws live name false)
    (Unique.Caller.eval_null (pos := c.arg))).consequence ?_ ?_
  · simp only [Unique.asset]
    iintro H
    iframe
  · intro _ _ _
    unfold replaced
    iintro H
    iexact H

def allocated (m : Memory) (n : Int) := Dynamic.install m (Dynamic.scalar n)

theorem replace (ops : Use p a V) (c : Call) (pos : String)
    (num : literal (info .int pos) n = .num n)
    (live : V.supports m d (Unique.targetOf q)) (name : localAt m d)
    (zero : m.blocks[0]? = some none) (runtime : m.constantFloor = none)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 3 ≤ 2^31) :
    Rule γ p (.live (.exec (c.put a d.id pos n) :: k) vs m) m (V.own γ d q) k vs
      (replaced V a γ (allocated m n) d q (some (m.blocks.size,n)) .fall) := by
  apply discard
  have nz := (Array.getElem?_eq_some_iff.mp zero).choose
  have add := Dynamic.scalar_allocated (m := m) n (by omega) runtime
  have next := ops.frame live (fun i lt _ => add.prior i lt)
  have invoke := ops.reset γ _ d q (some (m.blocks.size,n)) (.drop :: k) vs
    next (Unique.Target.fresh add) (fun _ => (add.prior _ nz).trans zero) ordinary
    (by rw [add.size]; change m.blocks.size+1+2 ≤ 2^31; omega)
  have arg : Eval p (lit pos n) m (.num n) m := by rw [← num]; exact Eval.lit
  refine invoke.unary_change (recv ops.toLaws live name false)
    (recv ops.toLaws next (name.after add.scopes) false) (Dynamic.new_scalar rfl arg (by omega)) ?_
  iintro ⟨W,H⟩
  imod Unique.asset.fresh add $$ W with ⟨W,A⟩
  imodintro
  iframe

theorem keepOther {r : Unique.Point} {cost : Nat} (ops : Use p a V)
    (left : V.supports m s r) (right : V.supports m d (some u))
    (ne : s.root ≠ d.root) (away : r ≠ some u)
    (change : Unique.Post m out cost (· = d.member) (some u)) :
    V.supports out s r := by
  apply ops.frame left
  intro i lt touched
  apply change.other i lt
  · intro eq
    rcases touched with own|rfl
    · exact ops.apart left right ne own (.inl (.inr eq))
    · exact ops.apart right left (Ne.symm ne) (.inr eq) (.inr rfl)
  · intro hit
    rcases touched with own|eq
    · exact ops.apart left right ne own (.inr hit)
    · exact away (eq.trans hit.symm)

structure Script where
  first : Test
  clear : Call
  retry : Test
  replace : Call
  lit : String
  deref : String
  get : String
  n : Int

structure Legal (c : Script) : Prop where
  refuse : c.first.yes = false
  accept : c.retry.yes = true
  num : literal (info .int c.lit) c.n = .num c.n

namespace Script
variable (c : Script) (a : Names) (s d : Unique.Site)
def last := Instr.exec (read a d.id c.deref c.get) :: tail
def put := Instr.exec (c.replace.put a d.id c.lit c.n) :: c.last a d
def move := Instr.exec (c.retry.stmt a s.id d.id) :: c.put a d
def release := Instr.exec (c.clear.clear a d.id) :: c.move a s d
def code := Instr.exec (c.first.stmt a s.id d.id) :: c.release a s d
end Script

def event (a : Names) (m : Memory) : Word :=
  [.entered ⟨⟨m.blocks.size+3,0⟩,0,a.destroy⟩]

/-- At the retry's successful return the receiver holds the first
    integer. The fresh allocation precedes deletion of this integer.
    Neither original allocation can survive the final cleanup. -/
theorem finish {hist : Word} (ops : Use p a V) (c : Script) (ok : Legal c)
    (ne : s.root ≠ d.root) (sc : m.scopes = [scope a s d,{}])
    (src : V.supports m s none) (dst : V.supports m d (some j))
    (name : localAt m d) (zero : m.blocks[0]? = some none)
    (cover : Covers m s d (· = j)) (room : m.blocks.size + 6 ≤ 2^31)
    (done : Finish p γ c.n (m.blocks.size+6) (hist ++ disposed a s d) post) :
    heap γ m ∗ V.own γ s none ∗ V.own γ d (some (j,x)) ⊢
      wp p (.live (c.put a d) [] m) hist post := by
  have rt : m.constantFloor = none := by rw [Memory.constantFloor,sc]; rfl
  have step := replace (q := some (j,x)) (k := c.last a d) (vs := []) (γ := γ)
    ops c.replace c.lit ok.num dst name zero rt (fun _ _ => rfl) (by omega)
  refine BIBase.Entails.trans ?_ ((step.frame (V.own γ s none)).use ?_)
  · iintro ⟨W,S,D⟩
    iframe
  intro e mid ev
  unfold replaced
  iintro ⟨W,⟨⟨%facts,D⟩,S⟩⟩
  obtain ⟨rfl,rfl,r,postReset⟩ := facts
  have nz := (Array.getElem?_eq_some_iff.mp zero).choose
  have add := Dynamic.scalar_allocated (m := m) c.n (by omega) rt
  have src' := ops.frame src (fun i lt _ => add.prior i lt)
  have dst' := ops.frame dst (fun i lt _ => add.prior i lt)
  have l := keepOther ops src' dst' ne (by simp) postReset
  have cover' : Covers mid s d (· = m.blocks.size) :=
    (cover.fresh c.n).reset postReset (fun _ w miss => w.resolve_left miss)
  have size : mid.blocks.size = m.blocks.size + 1 + 2 :=
    postReset.size.trans (congrArg (· + 2) add.size)
  have get := readValue (j := m.blocks.size) (n := c.n) (k := tail) (vs := []) (γ := γ)
    (pos := c.deref) (call := c.get) ops.toOps
    ((name.after add.scopes).after postReset.scopes) r (fun _ _ => rfl) (by omega)
  simp only [resume,show resetEvents a.destroy (allocated m c.n) (some (m.blocks.size,c.n)) = []
      from rfl,List.append_nil,Script.last]
  iapply (get.frame (V.own γ s none)).use (fun e out ev => by
    unfold observed
    iintro ⟨W,⟨⟨%facts,D⟩,S⟩⟩
    obtain ⟨rfl,rfl,r,read⟩ := facts
    have scopes := read.scopes.trans (postReset.scopes.trans (add.scopes.trans sc))
    have close := Client.close (hist := hist) (γ := γ) (post := post) (x := c.n) ops ne
      scopes (ops.keep l read) r (cover'.changed read) (by rw [read.size]; omega)
      (by rw [read.size,size]; exact done)
    simp only [resume,List.append_nil]
    iapply close $$ [$W $S $D]) $$ [$W $D $S]

theorem retry {hist : Word} (ops : Use p a V) (c : Script) (ok : Legal c)
    (ne : s.root ≠ d.root) (sc : m.scopes = [scope a s d,{}])
    (src : V.supports m s (some j)) (dst : V.supports m d none)
    (left : localAt m s) (right : localAt m d) (zero : m.blocks[0]? = some none)
    (cover : Covers m s d (· = j)) (room : m.blocks.size + 7 ≤ 2^31)
    (done : Finish p γ c.n (m.blocks.size+7) (hist ++ disposed a s d) post) :
    heap γ m ∗ V.own γ s (some (j,x)) ∗ V.own γ d none ⊢
      wp p (.live (c.move a s d) [] m) hist post := by
  refine (send (γ := γ) (vs := []) (k := c.put a d) (x := some (j,x)) (y := none)
    ops.toOps c.retry ok.accept.symm ne left right src dst zero
    (fun _ _ => rfl) (by omega)).use ?_
  intro e out ev
  simp only [sent,source,destination,moves,Option.isSome_some,Option.isNone_none,
    Bool.and_self,↓reduceIte,Unique.targetOf,Option.map_some,Option.map_none,true_and]
  iintro ⟨W,⟨%facts,S,D⟩⟩
  obtain ⟨rfl,rfl,l,r,effect⟩ := facts
  have last := finish (hist := hist) (γ := γ) (post := post) (x := x) ops c ok ne
    (effect.scopes.trans sc) l r (right.after effect.scopes) (effect.dead _ zero)
    (cover.changed effect) (by rw [effect.size]; omega) (by rw [effect.size]; exact done)
  simp only [resume,List.append_nil]
  iapply last $$ [$W $S $D]

theorem run (ops : Use p a V) (c : Script) (ok : Legal c)
    (h : Start p a V s d m j x (some (u,y)) (c.code a s d))
    (away : j ≠ u) (room : m.blocks.size + 15 ≤ 2^31) :
    Complete p c.n (m.blocks.size+15) (event a m ++ disposed a s d) := by
  intro γ post done
  apply h.run
  refine (send (γ := γ) (vs := []) (k := c.release a s d) (x := some (j,x)) (y := some (u,y))
    ops.toOps c.first ok.refuse.symm h.ne h.left h.right h.src h.dst h.zero
    (fun _ _ => rfl) (by omega)).use ?_
  intro e mid ev
  simp only [sent,source,destination,moves,Option.isSome_some,Option.isNone_some,
    Bool.and_false,Bool.false_eq_true,↓reduceIte,Unique.targetOf,Option.map_some,false_and]
  iintro ⟨W,⟨%facts,S,D⟩⟩
  obtain ⟨rfl,rfl,l,r,unchanged⟩ := facts
  have size := unchanged.size
  have release := clear (γ := γ) (k := c.move a s d) (vs := []) (q := some (u,y)) ops
    c.clear r (h.right.after unchanged.scopes) (fun _ _ => rfl) (by omega)
  simp only [resume,List.nil_append,Script.release]
  iapply (release.frame (V.own γ s (some (j,x)))).use (fun e out ev => by
    unfold replaced
    iintro ⟨W,⟨⟨%facts,D⟩,S⟩⟩
    obtain ⟨rfl,rfl,r',effect⟩ := facts
    have l' := keepOther ops l r h.ne (by simpa) effect
    have cover : Covers out s d (· = j) := by
      refine (h.cover.changed unchanged).reset effect ?_
      intro i w miss
      exact w.resolve_right (fun eq => miss (Option.some.inj eq.symm))
    have zero : out.blocks[0]? = some none := by
      have hole := unchanged.dead _ h.zero
      obtain ⟨_,alloc,_⟩ := ops.target r
      exact (effect.other _ (Array.getElem?_eq_some_iff.mp hole).choose
        (Ne.symm (ops.nz r)) (fun eq => alloc.nz (Option.some.inj eq))).trans hole
    have after : out.blocks.size = mid.blocks.size + 7 := effect.size
    have scopes := effect.scopes.trans unchanged.scopes
    have next := retry (hist := event a m) (γ := γ) (post := post) (x := x) ops c ok
      h.ne (scopes.trans h.sc) l' r' (h.left.after scopes) (h.right.after scopes)
      zero cover (by omega) (by rw [after,size]; exact done)
    have word : resetEvents a.destroy mid none = event a m := by
      unfold resetEvents event
      rw [size]
      rfl
    simp only [resume,List.nil_append,word]
    iapply next $$ [$W $S $D]) $$ [$W $D $S]

#print axioms clear
#print axioms replace
#print axioms finish
#print axioms retry
#print axioms run

end Owner.Client.Recovery
