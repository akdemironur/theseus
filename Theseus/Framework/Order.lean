import Theseus.Logic.Start
import Theseus.Logic.SourceMode

/-! Binary calls with visible argument effects. The general rule covers
the actual invocation instruction, with different arguments, memories
and observations. For ordinary C++20 calls see N4861 [expr.call]/8 and
[intro.execution]/8. The receiver must be first for a method. -/

noncomputable section
namespace Theseus.Framework.Order
open Logic Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {a b : Expr} {i j : Info} {f : String}
  {m mid out lr rl : Memory} {x y u v : Value} {k : Code} {vs : Stack}
  {w h h' : Word} {P : Assertion} {Φ : Post}

/-- A pair evaluated in one specified order, with the rest of the
machine left open. Every internal scheduling choice must be covered. -/
def Pair (p : Program) (a b : Expr) (m : Memory) (x y : Value) (out : Memory)
    (word : Word) : Prop :=
  ∀ k vs, Segment p (.live (.eval a :: .eval b :: k) vs m)
    (.live k (y :: x :: vs) out) word

theorem Pair.ofEval (first : Eval p a m x mid) (second : Eval p b mid y out) :
    Pair p a b m x y out [] :=
  fun _ _ => (first _ _).trans (second _ _)

/-- Both continuations see values in parameter order via gather. The
precondition (including any frame) is available on each alternative.
No state or observation is dropped by joining on a common post. -/
theorem wp_call (left : Pair p a b m x y lr h)
    (resumeLeft : ∀ order stack, gather order stack = ([x,y],vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) stack lr) (w ++ h) Φ)
    (right : isMethod p f = false → Pair p b a m v u rl h')
    (resumeRight : isMethod p f = false → ∀ order stack, gather order stack = ([u,v],vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) stack rl) (w ++ h') Φ) :
    P ⊢ wp p (.live (.eval (.call i f [a,b]) :: k) vs m) w Φ := by
  apply wp_call_orders
  intro t step
  have first : P ⊢ wp p (.live (callCode i f [a,b].zipIdx ++ k) vs m) w Φ :=
    Segment.wp (left _ _) (resumeLeft [0,1] (y :: x :: vs) rfl)
  cases step with
  | call => exact first
  | callOrder _ order =>
    have mem := mem_permutations_iff.mpr order.1
    change _ ∈ [[(a,0),(b,1)],[(b,1),(a,0)]] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact first
    · have free : isMethod p f = false := by
        cases hm : isMethod p f with
        | false => rfl
        | true => cases order.2 hm
      exact Segment.wp (right free _ _) (resumeRight free [1,0] (u :: v :: vs) rfl)

/-- Silent scalar operands. Keep both normal continuations open. -/
theorem wp_eval {m₁ m₂ : Memory}
    (left : Eval p a m x m₁) (rightAfter : Eval p b m₁ y lr)
    (right : Eval p b m v m₂) (leftAfter : Eval p a m₂ u rl)
    (onLeft : ∀ order stack, gather order stack = ([x,y],vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) stack lr) w Φ)
    (onRight : ∀ order stack, gather order stack = ([u,v],vs) →
      P ⊢ wp p (.live (.invoke i f order :: k) stack rl) w Φ) :
    P ⊢ wp p (.live (.eval (.call i f [a,b]) :: k) vs m) w Φ := by
  refine wp_call (.ofEval left rightAfter) ?_ (fun _ => .ofEval right leftAfter) ?_
  · simpa only [List.append_nil] using onLeft
  · intro _
    simpa only [List.append_nil] using onRight

/-- Direct call by value. Expose the capacity checks and both parameter
bindings before entering the body. -/
theorem invoke {order : List Nat} {stack : Stack} {id other : String} {body : Stmt}
    (args : gather order stack = ([x,y],vs))
    (lookup : p.funcs.find? (·.name == f) =
      some ⟨f,[⟨id,.int,false⟩,⟨other,.int,false⟩],.int,body,false⟩)
    (free : id ≠ "this") (direct : isVirtual f = false) (runtime : m.inConstant = false)
    (first : bindParam m.enter ⟨id,.int,false⟩ x = .ok mid)
    (second : bindParam mid ⟨other,.int,false⟩ y = .ok out) :
    To p (.live (.invoke i f order :: k) stack m)
      (.live (.exec body :: .endCall f .int :: k) vs out) := by
  refine Segment.one ?_ rfl
  change [(dispatch p (.invoke i f order) k stack m).2] = _
  have hm : isMethod p f = false := by simp [isMethod, direct, lookup, free]
  have enter : enterFunction p f [x,y] k vs m = .ok
      (.live (.exec body :: .endCall f .int :: k) vs out) := by
    simp [enterFunction, lookup, runtime, free, List.foldlM, first, second,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  simp [dispatch, direct, Theseus.invoke, args, hm, lookup, enter, checked]

theorem endCall (empty : m.actions = []) :
    To p (.live (.jump .ret :: .endCall f .int :: k) (x :: vs) m)
      (.live k (x :: vs) m.leave) := by
  refine To.step ?_ rfl (Arguments.leave empty)
  change [(dispatch p (.jump .ret) (.endCall f .int :: k) (x :: vs) m).2] = _
  rfl

variable {id other : String} {n r z d : Int}
open Source

/-- Evaluation updating a single, arbitrarily located scalar. The result
may differ from the value stored. -/
def Arg (p : Program) (id : String) (n : Int) (e : Expr) (z r : Int) : Prop :=
  ∀ s : Slot id, Eval p e (s.atValue n) (.num r) (s.atValue z)

theorem Arg.postInc (ty : i.ty = .int) (bound : Fits (n+1)) :
    Arg p id n (.unary i "++" true (.var j id)) (n+1) n := by
  intro s
  rw [← s.overwrite n (n+1)]
  have live := s.access n
  exact Eval.postinc (Eval.var s.get) ty live.modifiable live.load bound (live.write _)

/-- Assignment followed by lvalue-to-rvalue conversion for a value parameter. -/
theorem Arg.assign {cast : Info} (rhs : Reads p (single id n) b z) :
    Arg p id n (.cast cast "LValueToRValue" (.binary i "=" (.var j id) b)) z z := by
  intro s
  rw [← s.overwrite n z]
  exact Eval.load (Eval.assign (rhs _ (s.valid n)) (Eval.var s.get) (s.access n))
    ((s.access n).put z)

theorem Arg.read (rhs : Reads p (single id n) a r) : Arg p id n a n r :=
  fun s => rhs _ (s.valid n)

def two (id : String) (n : Int) (other : String) (z : Int) : Context :=
  fun a b => single id n a b ∨ single other z a b

private def cell (v : Int) : Block :=
  {storage := .auto, size := 1, ty := some .int, fill := .uninit,
   cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num v)}

private def sub (m : Memory) (j : Nat) : Addr := ⟨m.blocks.size + j,0⟩

private def params (m : Memory) (id : String) (n : Int) (other : String) (z : Int) : Memory :=
  ⟨(m.blocks.push (some (cell n))).push (some (cell z)),
    {names := [(other,sub m 1),(id,sub m 0)], owned := [(sub m 1).block,(sub m 0).block]}
      :: m.scopes⟩

/-- Two consumed allocation indices. Caller cells and scopes are unchanged. -/
def after (m : Memory) : Memory := {m with blocks := (m.blocks.push none).push none}

private theorem retire : (params m id n other z).leave = after m := by
  let bs := m.blocks
  have retire₁ :
      Memory.retire ((bs.push (some (cell n))).push (some (cell z))).size
        ((bs.push (some (cell n))).push (some (cell z))) (bs.size+1) =
      (bs.push (some (cell n))).push none := by
    rw [Array.size_push, Memory.retire]
    simp only [Array.getElem?_push, Array.size_push, ↓reduceIte]
    change ((bs.push (some (cell n))).push _).setIfInBounds (bs.size+1) none = _
    simp [Array.setIfInBounds, Array.set_push]
  have retire₀ :
      Memory.retire ((bs.push (some (cell n))).push none).size
        ((bs.push (some (cell n))).push none) bs.size =
      (bs.push none).push none := by
    rw [Array.size_push, Memory.retire]
    simp only [Array.getElem?_push, Array.size_push, Nat.ne_add_one, ↓reduceIte]
    change ((bs.push (some (cell n))).push none).setIfInBounds bs.size none = _
    simp [Array.setIfInBounds, Array.set_push]
    omega
  simp only [Array.size_push] at retire₁ retire₀
  simp only [Memory.leave, params, sub, Nat.add_zero, List.foldl_cons, List.foldl_nil,
    Array.getElem?_push, Array.size_push, ↓reduceIte, Memory.expire]
  rw [retire₁]
  change (match ((bs.push (some (cell n))).push none)[bs.size]? with
    | some (some {storage := .member, ..}) => (⟨(bs.push (some (cell n))).push none, m.scopes⟩ : Memory)
    | _ => (⟨(bs.push (some (cell n))).push none, m.scopes⟩ : Memory).expire bs.size) = _
  simp only [Array.getElem?_push, Array.size_push, Nat.ne_add_one, ↓reduceIte, Memory.expire]
  rw [retire₀]
  rfl

private theorem values (different : id ≠ other) (capacity : m.blocks.size ≠ 0)
    (runtime : m.constantFloor = none) :
    ∀ a b, two id n other z a b → Access (params m id n other z).enter a b := by
  have fst : HasInt (params m id n other z).enter (sub m 0) (cell n) n := by
    refine ⟨capacity,rfl,?_,rfl,rfl,rfl,rfl,Std.TreeMap.getD_insert_self,runtime⟩
    simp [Memory.enter, params, sub, Array.getElem?_push]
  have snd : HasInt (params m id n other z).enter (sub m 1) (cell z) z := by
    refine ⟨Nat.succ_ne_zero _,rfl,?_,rfl,rfl,rfl,rfl,Std.TreeMap.getD_insert_self,runtime⟩
    simp only [Memory.enter, params, sub, Array.getElem?_push, Array.size_push, ↓reduceIte]
  rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · refine ⟨_,?_,fst.load⟩
    simp [Memory.lookup,Memory.enter,params,List.findSome?,List.lookup,beq_eq_false_iff_ne.mpr different]
    rfl
  · refine ⟨_,?_,snd.load⟩
    simp [Memory.lookup,Memory.enter,params,List.findSome?,List.lookup]
    rfl

/- The C++ ABI key for a non-template global function with two int
parameters. Its lookup, return type and exception flag are rechecked. -/
def byValue (name : String) := "_Z" ++ toString name.utf8ByteSize ++ name ++ "ii"

/-- An open callee contract. Includes parameter cleanup. -/
def Calculate (p : Program) (f : String) (n z r : Int) : Prop :=
  ∀ i k vs m order stack, gather order stack = ([.num n,.num z],vs) →
    m.blocks.size ≠ 0 → m.blocks.size + 1 < 2^31 → m.constantFloor = none →
    To p (.live (.invoke i f order :: k) stack m) (.live k (.num r :: vs) (after m))

theorem Calculate.prove
    (lookup : p.funcs.find? (·.name == f) =
      some ⟨f,[⟨id,.int,false⟩,⟨other,.int,false⟩],.int,.block [.ret (some a)],false⟩)
    (free : id ≠ "this") (direct : isVirtual f = false) (different : id ≠ other)
    (read : Reads p (two id n other z) a r) : Calculate p f n z r := by
  intro i k vs m order stack args capacity room runtime
  let bound : Memory := ⟨m.blocks.push (some (cell n)),
    {names := [(id,sub m 0)], owned := [(sub m 0).block]} :: m.scopes⟩
  have first : bindParam m.enter ⟨id,.int,false⟩ (.num n) = .ok bound := by
    have smaller : ¬ m.enter.blocks.size ≥ 2^31 := by change ¬m.blocks.size ≥ 2^31; omega
    simp [bindParam, Memory.bind, Memory.reserve, smaller, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    rfl
  have second : bindParam bound ⟨other,.int,false⟩ (.num z) = .ok (params m id n other z) := by
    have smaller : ¬ bound.blocks.size ≥ 2^31 := by simp [bound, Nat.not_le_of_lt room]
    simp [bindParam, Memory.bind, Memory.reserve, smaller, Bind.bind, Except.bind, Pure.pure,
      Except.pure]
    rw [show bound.blocks.size = m.blocks.size+1 by simp [bound]]
    rfl
  refine To.compose (invoke args lookup free direct
    (by simp [Memory.inConstant, runtime]) first second) ?_
  refine To.compose Arguments.block
    (To.compose (Arguments.ret (read _ (values different capacity runtime))) ?_)
  refine To.compose (Arguments.jumpScope rfl) ?_
  rw [← retire (id := id) (n := n) (other := other) (z := z)]
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  refine endCall ?_
  change (params m id n other z).actions = []
  simp [Memory.actions, params, empty]

variable {m₁ m₂ lstore rstore lx ly rx ry lval rval : Int}

/-- Execute a call in an arbitrary continuation with a symbolic integer.
No caller, address, scope layout or observation is fixed. The two
continuations receive the exact post-argument memory with the two
callee slots retired. The implementation can be hidden behind Calculate. -/
theorem wp_args (s : Slot id) (room : s.mem.blocks.size + 1 < 2^31)
    (left : Arg p id n a m₁ lx) (rightAfter : Arg p id m₁ b lstore ly)
    (right : Arg p id n b m₂ ry) (leftAfter : Arg p id m₂ a rstore rx)
    (callLeft : Calculate p f lx ly lval) (callRight : Calculate p f rx ry rval)
    (resumeLeft : P ⊢ wp p (.live k (.num lval :: vs) (after (s.atValue lstore))) w Φ)
    (resumeRight : P ⊢ wp p (.live k (.num rval :: vs) (after (s.atValue rstore))) w Φ) :
    P ⊢ wp p (.live (.eval (.call i f [a,b]) :: k) vs (s.atValue n)) w Φ := by
  have capacity (z : Int) : (s.atValue z).blocks.size ≠ 0 :=
    Nat.ne_of_gt (Nat.zero_lt_of_lt (s.access z).bound)
  have space (z : Int) : (s.atValue z).blocks.size + 1 < 2^31 := by
    simpa [Slot.atValue,putInt] using room
  refine wp_eval (left s) (rightAfter s) (right s) (leftAfter s) ?_ ?_
  · intro order stack gathered
    exact To.wp (callLeft i k vs _ order stack gathered (capacity _) (space _) s.live.runtime)
      resumeLeft
  · intro order stack gathered
    exact To.wp (callRight i k vs _ order stack gathered (capacity _) (space _) s.live.runtime)
      resumeRight

variable {γ : GName} {R : Assertion}

private theorem transfer (s : Slot id) (z : Int)
    (resume : world γ (after (s.atValue z)) ∗ point γ s.addr s.block.generation z ∗ R ⊢
      wp p (.live k vs (after (s.atValue z))) w Φ) :
    world γ (s.atValue n) ∗ point γ s.addr s.block.generation n ∗ R ⊢
      wp p (.live k vs (after (s.atValue z))) w Φ := by
  have append : world γ (s.atValue z) ⊢ world γ (after (s.atValue z)) := by
    apply world.transport
    intro j b x live
    refine live.transport ?_ live.runtime
    have lt : j < (s.atValue z).blocks.size := live.bound
    simp only [after,Array.getElem?_push,Array.size_push, Nat.ne_of_lt lt,
      Nat.ne_of_lt (Nat.lt_succ_of_lt lt), ↓reduceIte]
  have write := write_point (γ := γ) (s.access n) z
  rw [s.overwrite,show (s.cell n).generation = s.block.generation from rfl] at write
  refine BIBase.Entails.trans ?_ wp_update
  iintro ⟨W,X,F⟩
  imod write $$ [$W $X] with ⟨W,X⟩
  imodintro
  ihave W := append $$ W
  iapply resume $$ [$W $X $F]

/-- Update the scalar permission at its existing generation, keep a
disjoint frame, then dispatch the matching return and memory together. -/
theorem wp_owned (s : Slot id) (room : s.mem.blocks.size + 1 < 2^31)
    (left : Arg p id n a m₁ lx) (rightAfter : Arg p id m₁ b lstore ly)
    (right : Arg p id n b m₂ ry) (leftAfter : Arg p id m₂ a rstore rx)
    (callLeft : Calculate p f lx ly lval) (callRight : Calculate p f rx ry rval)
    (resumeLeft : world γ (after (s.atValue lstore)) ∗ point γ s.addr s.block.generation lstore ∗ R ⊢
      wp p (.live k (.num lval :: vs) (after (s.atValue lstore))) w Φ)
    (resumeRight : world γ (after (s.atValue rstore)) ∗ point γ s.addr s.block.generation rstore ∗ R ⊢
      wp p (.live k (.num rval :: vs) (after (s.atValue rstore))) w Φ) :
    world γ (s.atValue n) ∗ point γ s.addr s.block.generation n ∗ R ⊢
      wp p (.live (.eval (.call i f [a,b]) :: k) vs (s.atValue n)) w Φ :=
  wp_args s room left rightAfter right leftAfter callLeft callRight
    (transfer s _ resumeLeft) (transfer s _ resumeRight)

private def localCell (id : String) (n : Int) := {cell n with localDecl := some id}
private def start (id other : String) (n : Int) : Memory :=
  let m : Memory := {}
  let reserved : Block :=
    { storage := .auto, phase := .reserved, localDecl := some other,
      ty := some .int, size := 1, fill := .uninit, cells := ∅ }
  ⟨(m.blocks.push (some (localCell id n))).push (some reserved),
   {names := [(other,sub m 1),(id,sub m 0)], owned := [(sub m 1).block,(sub m 0).block]}
     :: m.scopes⟩

private def scalar (different : id ≠ other) (n : Int) : Slot id :=
  ⟨start id other n, sub {} 0, localCell id n, n,
    by
      simp [Memory.lookup, start, List.lookup, beq_eq_false_iff_ne.mpr different]
      rfl,
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

private def rest (i : Info) (other : String) (result : Expr) : Code :=
  [.initLocal i ⟨other,.int,false⟩ (sub {} 1),.exec (.ret (some result)),
    .leave,.endCall "main" .int]

variable {result : Expr} {Q : Int → Prop}

private theorem finish (different : id ≠ other)
    (read : Reads p (two id z other r) result d) (ok : Q d) :
    world γ (after ((scalar different n).atValue z)) ∗ point γ (sub {} 0) 0 z ∗ R ⊢
      wp p (.live (rest i other result) [.num r] (after ((scalar different n).atValue z))) w
      (results Q (fun _ => False)) := by
  let bs := (({} : Memory).blocks.push (some (localCell id z))).push (some (localCell other r))
  let final : Memory := { after (start id other z) with blocks := (bs.push none).push none }
  iintro ⟨W,X,-⟩
  ihave %proof := agreement γ _ (sub {} 0) 0 z $$ [$W $X]
  obtain ⟨b,live,_⟩ := proof
  have post : HasInt final (sub {} 0) b z := live.transport rfl rfl
  have locals : ∀ a b, two id z other r a b → Access final a b := by
    rintro a b (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨sub {} 0, ?_, post.load⟩
      simp [Memory.lookup, final, after, start, List.lookup, beq_eq_false_iff_ne.mpr different]
      rfl
    · refine ⟨sub {} 1, ?_, rfl⟩
      simp [Memory.lookup, final, after, start, List.lookup]
      rfl
  have run : ⊢ wp p (.live (rest i other result) [.num r] (after ((scalar different n).atValue z))) w
      (results Q (fun _ => False)) := by
    refine To.wp (Arguments.initInt (out := final) rfl) ?_
    refine To.wp (Arguments.ret (read _ locals)) ?_
    refine To.wp (Arguments.jumpScope rfl) ?_
    refine To.wp (Arguments.mainReturn rfl) ?_
    apply wp_end
    unfold results
    iintro -
    ipureintro
    exact ok
  iapply run

/-- Source composition for two locals, a direct binary initializer and
an arithmetic return. All IDs and operands are inferred from initial. -/
theorem main {L R : Int}
    (entry : initial p = .live [.exec (.block [
      .seq [.decl ⟨id,.int,false⟩ (.lit j n)],
      .seq [.decl ⟨other,.int,false⟩ (.call i f [a,b])],.ret (some result)]),
      .endCall "main" .int] [] {})
    (different : id ≠ other) (literalOK : literal j n = .num n)
    (left : Arg p id n a m₁ lx) (rightAfter : Arg p id m₁ b lstore ly)
    (right : Arg p id n b m₂ ry) (leftAfter : Arg p id m₂ a rstore rx)
    (callLeft : Calculate p f lx ly lval) (callRight : Calculate p f rx ry rval)
    (evalLeft : Reads p (two id lstore other lval) result L)
    (evalRight : Reads p (two id rstore other rval) result R)
    (checkLeft : Q L) (checkRight : Q R) :
    VerifiedMain p Q (fun _ => False) := by
  intro γ
  rw [entry]
  refine To.wp Arguments.block (To.wp Arguments.seq ?_)
  let m : Memory := {}
  let first : Memory := ⟨m.blocks.push (some (localCell id n)),
    {names := [(id,sub m 0)], owned := [(sub m 0).block]} :: m.scopes⟩
  refine To.wp (Arguments.declLit (out := first) rfl ?_) ?_
  · rw [literalOK]
    rfl
  refine To.wp Arguments.seq (To.wp (Arguments.declCall (out := start id other n) rfl) ?_)
  let s := scalar different n
  change iprop(world γ {} ⊢ wp p
    (.live (.eval (.call i f [a,b]) :: rest i other result) [] (s.atValue n)) []
    (results Q (fun _ => False)))
  have rule := wp_owned (γ := γ) (i := i) (k := rest i other result) (vs := [])
    (w := []) (R := iprop(⌜True⌝)) s (by change 4 < 2^31; decide)
    left rightAfter right leftAfter callLeft callRight
    (finish different evalLeft checkLeft) (finish different evalRight checkRight)
  refine BIBase.Entails.trans ?_ wp_update
  iintro W
  have alloc := start_one (γ := γ) (s.access n)
  rw [show (s.cell n).generation = s.block.generation from rfl] at alloc
  imod alloc $$ W with ⟨W,X⟩
  imodintro
  iapply rule
  iframe

open Lean Meta Elab Tactic

private def site (e : Lean.Expr) : MetaM String := do
  let info ← mkAppM ``Theseus.Expr.info #[e]
  let atLoc ← whnf (← mkAppM ``Info.atLoc #[info])
  return (getStringValue? atLoc).getD ""

/-- One source boundary. Generated arithmetic goals retain the site of
the operation or return and the corresponding argument order. -/
elab "cpp_order_step" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  let others := (← getGoals).drop 1
  let mut loc := ""
  match_expr g with
  | VerifiedMain _ _ _ =>
    evalTactic (← `(tactic| apply Theseus.Framework.Order.main rfl (by decide) rfl))
    for goal in ← getGoals do
      if others.contains goal then continue
      let type ← instantiateMVars (← goal.getType)
      let_expr Reads _ _ e _ := type | continue
      loc ← site e
      break
  | Arg _ _ _ e _ _ =>
    loc ← site e
    evalTactic (← `(tactic| first | apply Arg.postInc rfl | apply Arg.assign | apply Arg.read))
  | Calculate _ _ _ _ _ =>
    evalTactic (← `(tactic| apply Calculate.prove rfl (by decide) rfl (by decide)))
  | Reads _ _ e _ =>
    loc ← site e
    evalTactic (← `(tactic| first
      | exact Reads.var (.inl ⟨rfl,rfl⟩)
      | exact Reads.var (.inr ⟨rfl,rfl⟩)
      | cpp_read_step))
  | _ => throwError "expected a binary call goal"
  for goal in ← getGoals do
    if loc.isEmpty || others.contains goal then continue
    let type ← instantiateMVars (← goal.getType)
    if [``Arg,``Reads,``Calculate].any type.isAppOf then continue
    goal.setTag ((← goal.getTag) ++ Name.mkSimple loc)

macro "cpp_order" : tactic =>
  `(tactic| (repeat' cpp_order_step
             all_goals try first | decide | (unfold Fits; decide) | cpp_range))

end Theseus.Framework.Order
