# Program logic signatures

These are Lean's inferred types for the program logic entries in
[Audit.lean](../tests/Audit.lean). The last three tests instantiate
the public frame rule inside the audit module. All preceding names
are exported by the indicated project modules. See [the guide](Logic.md)
for the contract definitions, assumptions and client files.

Regenerate after building with
`python3 scripts/logic_signatures.py > docs/LogicSignatures.md`.

## Interpretation and adequacy

```lean
Theseus.Logic.allocate (m : Memory) : ⊢ |==> ∃ γ, Logic.world γ m

Theseus.Logic.cellKey.inj {a a' : Addr} (h : Logic.cellKey a = Logic.cellKey a') : a = a'

Theseus.Logic.ticket.exclusive {γ : Iris.GName} {k : Logic.Key} {e e' : Logic.Entry} :
  Logic.ticket γ k e ∗ Logic.ticket γ k e' ⊢ False

Theseus.Logic.inventory.allocate (P : Logic.Facts) : ⊢ |==> ∃ γ, Logic.inventory γ P

Theseus.Logic.inventory.map {γ : Iris.GName} {P Q : Logic.Facts}
  (tr : ∀ (j : Logic.Key) (x : Logic.Entry), P j x → Q j x) : Logic.inventory γ P ⊢ Logic.inventory γ Q

Theseus.Logic.inventory.lookup {γ : Iris.GName} {k : Logic.Key} {e : Logic.Entry} {P : Logic.Facts} :
  Logic.inventory γ P ∗ Logic.ticket γ k e ⊢ ⌜P k e⌝

Theseus.Logic.inventory.issue {γ : Iris.GName} {k : Logic.Key} {e : Logic.Entry} {P Q : Logic.Facts}
  (free : ∀ (x : Logic.Entry), ¬P k x) (tr : Logic.ExceptKey k P Q) (new : Q k e) :
  Logic.inventory γ P ⊢ |==> (Logic.inventory γ Q ∗ Logic.ticket γ k e)

Theseus.Logic.inventory.update {γ : Iris.GName} {k : Logic.Key} {e e' : Logic.Entry} {P Q : Logic.Facts}
  (tr : Logic.ExceptKey k P Q) (new : Q k e') :
  Logic.inventory γ P ∗ Logic.ticket γ k e ⊢ |==> (Logic.inventory γ Q ∗ Logic.ticket γ k e')

Theseus.Logic.inventory.retire {γ : Iris.GName} {k : Logic.Key} {e : Logic.Entry} {P Q : Logic.Facts}
  (tr : Logic.ExceptKey k P Q) : Logic.inventory γ P ∗ Logic.ticket γ k e ⊢ |==> Logic.inventory γ Q

Theseus.Logic.initialize_point {γ : Iris.GName} {m m' : Memory} {a : Addr} {b : Block} {n : Int}
  (h : Logic.HasInt m' a b n) (free : ∀ (c : Block) (z : Int), ¬Logic.HasInt m a c z) (pres : Logic.Preserves m m' a) :
  Logic.world γ m ⊢ |==> (Logic.world γ m' ∗ Logic.point γ a b.generation n)

Theseus.Logic.exclusive (γ : Iris.GName) (a : Addr) (g g' : Nat) (n n' : Int) :
  Logic.point γ a g n ∗ Logic.point γ a g' n' ⊢ False

Theseus.Logic.agreement (γ : Iris.GName) (m : Memory) (a : Addr) (g : Nat) (n : Int) :
  Logic.world γ m ∗ Logic.point γ a g n ⊢ ⌜∃ b, Logic.HasInt m a b n ∧ b.generation = g⌝

Theseus.Logic.world.transport {γ : Iris.GName} {m out : Memory}
  (tr : ∀ (j : Nat) (b : Block) (n : Int), Logic.HasInt m { block := j } b n → Logic.HasInt out { block := j } b n) :
  Logic.world γ m ⊢ Logic.world γ out

Theseus.Logic.point_access {m : Memory} {a : Addr} {g : Nat} {n : Int} {γ : Iris.GName} :
  Logic.world γ m ∗ Logic.point γ a g n ⊢
    ⌜m.load (Value.loc a) = Except.ok (Value.num n) ∧ m.modifiable (Value.loc a) = Except.ok ()⌝

Theseus.Logic.fresh_point {γ : Iris.GName} {m m' : Memory} {a : Addr} {b : Block} {n : Int} (h : Logic.HasInt m' a b n)
  (new : m.blocks[a.block]? = none) (pres : Logic.Preserves m m' a) :
  Logic.world γ m ⊢ |==> (Logic.world γ m' ∗ Logic.point γ a b.generation n)

Theseus.Logic.write_frame {m : Memory} {a : Addr} {n : Int} {b : Block} {γ : Iris.GName} (h : Logic.HasInt m a b n)
  (z : Int) (R : Logic.Assertion) :
  Logic.world γ m ∗ Logic.point γ a b.generation n ∗ R ⊢
    |==> (Logic.world γ (Logic.putInt m a b z) ∗ Logic.point γ a b.generation z ∗ R)

Theseus.Logic.end_point {γ : Iris.GName} {m m' : Memory} {a : Addr} {n : Int} {g : Nat}
  (_dead : m'.blocks[a.block]? = some none) (pres : Logic.Preserves m m' a) :
  Logic.world γ m ∗ Logic.point γ a g n ⊢ |==> Logic.world γ m'

Theseus.Logic.stale {γ : Iris.GName} {m : Memory} {a : Addr} {n : Int} {g : Nat}
  (dead : m.blocks[a.block]? = some none) : Logic.world γ m ∗ Logic.point γ a g n ⊢ False

Theseus.Logic.wrong_generation {m : Memory} {a : Addr} {g : Nat} {n : Int} {b : Block} {γ : Iris.GName}
  (slot : m.blocks[a.block]? = some (some b)) (ne : g ≠ b.generation) : Logic.world γ m ∗ Logic.point γ a g n ⊢ False

Theseus.Logic.wp_unfold {p : Program} {s : State} {w : Logic.Word} {Φ : Logic.Post} :
  Logic.wp p s w Φ = Logic.pre p Φ (fun t v => Logic.wp p t v Φ) s w

Theseus.Logic.wp_next {p : Program} {w : Logic.Word} {Φ : Logic.Post} {P : Logic.Assertion} {k : Code} {vs : Stack}
  {m : Memory}
  (h :
    ∀ (t : State),
      Step p Policy.all (State.live k vs m) t → P ⊢ Logic.wp p t (w ++ RollbackTrace.observe (State.live k vs m) t) Φ) :
  P ⊢ Logic.wp p (State.live k vs m) w Φ

Theseus.Logic.wp_walk {p : Program} {s : State} {w v : Logic.Word} {Φ : Logic.Post} {o : Outcome} {φ : Prop}
  (path : RollbackTrace.Walk p Policy.all s v (State.final o)) (post : Φ (w ++ v) o ⊢ ⌜φ⌝) :
  ∃ n, Logic.wp p s w Φ ⊢ ▷^[n] ⌜φ⌝

Theseus.Logic.closed_post {p : Program} {v : Logic.Word} {Φ : Logic.Post} {o : Outcome} {φ : Prop}
  (h : ∀ (γ : Iris.GName), Logic.initialWorld γ (initial p) ⊢ Logic.wp p (initial p) [] Φ)
  (path : RollbackTrace.Walk p Policy.all (initial p) v (State.final o)) (post : Φ v o ⊢ ⌜φ⌝) : φ

Theseus.Logic.adequacy {p : Program} {Q : Int → Prop} {T : String → Prop} (h : Logic.VerifiedMain p Q T) (s : State)
  (path : Reaches p Policy.all (initial p) s) :
  match s, path with
  | State.live code values mem, path => ∃ t, Step p Policy.all s t
  | State.final (Outcome.normal n), path => Q n
  | State.final (Outcome.terminated r), path => T r
  | State.final (Outcome.fault f), path => False

Theseus.Logic.VerifiedMain.outcome {p : Program} {o : Outcome} {Q : Int → Prop} {T : String → Prop}
  (h : Logic.VerifiedMain p Q T) (path : OutcomeOf p o) : Logic.allowed Q T o

Theseus.Logic.VerifiedMain.only {p : Program} {o : Outcome} {z : Int}
  (h : Logic.VerifiedMain p (fun x => x = z) fun x => False) (path : OutcomeOf p o) : o = Outcome.normal z

Theseus.Logic.Segment.wp {p : Program} {s t : State} {w v : Logic.Word} {Φ : Logic.Post} {P : Logic.Assertion}
  (path : Logic.Segment p s t v) (rest : P ⊢ Logic.wp p t (w ++ v) Φ) : P ⊢ Logic.wp p s w Φ

Theseus.Logic.Segment.factor {p : Program} {s t : State} {v w : List RollbackTrace.Event} {o : Outcome}
  (h : Logic.Segment p s t w) (run : RollbackTrace.Walk p Policy.all s v (State.final o)) :
  RollbackTrace.Walk p Policy.all s w t ∧ ∃ rest, v = w ++ rest ∧ RollbackTrace.Walk p Policy.all t rest (State.final o)
```

## Indexed memory and scalar lifetimes

```lean
Theseus.Logic.Indexed.of_scalar {γ : Iris.GName} {m : Memory} : Logic.world γ m ⊢ Logic.Indexed.heap γ m

Theseus.Logic.Indexed.of_point {γ : Iris.GName} {a : Addr} {g : Nat} {n : Int} :
  Logic.point γ a g n ⊢ Logic.Indexed.integer γ a g n

Theseus.Logic.Indexed.exclusive {γ : Iris.GName} {a : Addr} {t t' : Ty} {ph ph' : Phase} {v w : Value} {g g' : Nat} :
  Logic.Indexed.cell γ a g t ph v ∗ Logic.Indexed.cell γ a g' t' ph' w ⊢ False

Theseus.Logic.Indexed.owner_exclusive {γ : Iris.GName} {t t' : Ty} {j size : Nat} {kind k : Storage} {n : Nat} :
  Logic.Indexed.owner γ j kind t size ∗ Logic.Indexed.owner γ j k t' n ⊢ False

Theseus.Logic.Indexed.agreement {γ : Iris.GName} {m : Memory} {a : Addr} {t : Ty} {ph : Phase} {v : Value} {g : Nat} :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g t ph v ⊢ ⌜∃ b, Logic.Indexed.Slot m a b g t ph v⌝

Theseus.Logic.Indexed.owner_agreement {γ : Iris.GName} {m : Memory} {t : Ty} {j size : Nat} {kind : Storage} :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.owner γ j kind t size ⊢ ⌜∃ b, Logic.Indexed.Allocation m j b kind t size⌝

Theseus.Logic.Indexed.stale {γ : Iris.GName} {m : Memory} {a : Addr} {t : Ty} {ph : Phase} {v : Value} {g : Nat}
  (dead : m.blocks[a.block]? = some none) : Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g t ph v ⊢ False

Theseus.Logic.Indexed.wrong_generation {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {t : Ty} {ph : Phase}
  {v : Value} {g : Nat} (present : m.blocks[a.block]? = some (some b)) (ne : b.generation ≠ g) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g t ph v ⊢ False

Theseus.Logic.Indexed.Slot.element {m : Memory} {a : Addr} {b : Block} {t : Ty} {ph : Phase} {v : Value} {g : Nat}
  (s : Logic.Indexed.Slot m a b g t ph v) : m.element a = Except.ok b

Theseus.Logic.Indexed.Slot.load {m : Memory} {a : Addr} {b : Block} {t : Ty} {v : Value} {g : Nat}
  (s : Logic.Indexed.Slot m a b g t Phase.live v) (readable : v ≠ Value.uninit) : m.load (Value.loc a) = Except.ok v

Theseus.Logic.Indexed.Slot.uninitialized {m : Memory} {a : Addr} {b : Block} {t : Ty} {g : Nat}
  (s : Logic.Indexed.Slot m a b g t Phase.live Value.uninit) :
  m.load (Value.loc a) = Except.error (Fault.ub "read of indeterminate value")

Theseus.Logic.Indexed.Slot.inactive {m : Memory} {a : Addr} {b : Block} {t : Ty} {ph : Phase} {v : Value} {g : Nat}
  (s : Logic.Indexed.Slot m a b g t ph v) (notLive : ph ≠ Phase.live) (w : Value) :
  (∃ f, m.load (Value.loc a) = Except.error f) ∧ ∃ f, m.write (Value.loc a) w = Except.error f

Theseus.Logic.Indexed.Slot.modifiable {m : Memory} {a : Addr} {b : Block} {t : Ty} {v : Value} {g : Nat}
  (s : Logic.Indexed.Slot m a b g t Phase.live v) : m.modifiable (Value.loc a) = Except.ok ()

Theseus.Logic.Indexed.Slot.write {m : Memory} {a : Addr} {b : Block} {t : Ty} {v : Value} {g : Nat}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (w : Value) :
  m.write (Value.loc a) w = Except.ok (Logic.Indexed.put m a b w)

Theseus.Logic.Indexed.Slot.after {m : Memory} {a : Addr} {b : Block} {t : Ty} {v w : Value} {g : Nat}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (typed : Logic.Indexed.Shape t w) :
  Logic.Indexed.Slot (Logic.Indexed.put m a b w) a
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := b.cells.insert a.index w, scalarPrefix := b.scalarPrefix,
      variants := b.variants, fields := b.fields, position := b.position, destructor := b.destructor,
      recordBytes := b.recordBytes, elements := b.elements, pending := b.pending, arraySite := b.arraySite,
      rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot, zeroed := b.zeroed }
    g t Phase.live w

Theseus.Logic.Indexed.Slot.frame {m : Memory} {a d : Addr} {b c : Block} {t t' : Ty} {ph' : Phase} {v w : Value}
  {g g' : Nat} (h : Logic.Indexed.Slot m a b g t Phase.live v) (other : Logic.Indexed.Slot m d c g' t' ph' w)
  (ne : a ≠ d) (new : Value) : ∃ c', Logic.Indexed.Slot (Logic.Indexed.put m a b new) d c' g' t' ph' w

Theseus.Logic.Indexed.Slot.preserves {m : Memory} {a : Addr} {b : Block} {t : Ty} {v : Value} {g : Nat}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (new : Value) :
  Logic.ExceptKey (Logic.cellKey a) (Logic.Indexed.Valid m) (Logic.Indexed.Valid (Logic.Indexed.put m a b new))

Theseus.Logic.Indexed.write {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {t : Ty} {v w : Value} {g : Nat}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (typed : Logic.Indexed.Shape t w) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g t Phase.live v ⊢
    |==> (Logic.Indexed.heap γ (Logic.Indexed.put m a b w) ∗ Logic.Indexed.cell γ a g t Phase.live w)

Theseus.Logic.Indexed.write_frame {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {t : Ty} {v w : Value} {g : Nat}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (typed : Logic.Indexed.Shape t w) (R : Logic.Assertion) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g t Phase.live v ∗ R ⊢
    |==> (Logic.Indexed.heap γ (Logic.Indexed.put m a b w) ∗ Logic.Indexed.cell γ a g t Phase.live w ∗ R)

Theseus.Logic.Indexed.heap.transport {γ : Iris.GName} {m out : Memory}
  (pres : ∀ (j : Nat) (b : Block), m.blocks[j]? = some (some b) → out.blocks[j]? = some (some b))
  (runtime : out.constantFloor = none) : Logic.Indexed.heap γ m ⊢ Logic.Indexed.heap γ out

Theseus.Logic.Indexed.preserve_slot {a : Addr} {b c : Block} {m out : Memory} {id : String} (old : m.IntSlot id a b)
  (next : out.IntSlot id a c) (frame : m.SlotFrame out a) :
  Logic.ExceptKey (Logic.cellKey a) (Logic.Indexed.Valid m) (Logic.Indexed.Valid out)

Theseus.Logic.Indexed.transition {γ : Iris.GName} {a : Addr} {b : Block} {m mid : Memory} {id : String} {g : Nat}
  {ph : Phase} {v : Value} {action : Memory.ScalarAction} (change : m.changeScalar id action = Except.ok (mid, a))
  (old : m.IntSlot id a b) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a g Ty.int ph v ⊢
    |==>
      (Logic.Indexed.heap γ mid ∗
        Logic.Indexed.cell γ a (if action = Memory.ScalarAction.reuse then b.generation + 1 else b.generation) Ty.int
          (if action = Memory.ScalarAction.reuse then Phase.reserved else Phase.ended) Value.uninit)

Theseus.Logic.Indexed.init_slot {γ : Iris.GName} {a : Addr} {b : Block} {mid : Memory} {id : String} {v : Value}
  (slot : mid.IntSlot id a b) (reserved : b.phase = Phase.reserved) (typed : Logic.Indexed.Shape Ty.int v) :
  ∃ out,
    mid.initScalar a v = Except.ok out ∧
      (Logic.Indexed.heap γ mid ∗ Logic.Indexed.cell γ a b.generation Ty.int Phase.reserved Value.uninit ⊢
        |==> (Logic.Indexed.heap γ out ∗ Logic.Indexed.cell γ a b.generation Ty.int Phase.live v))

Theseus.Logic.Indexed.replace {γ : Iris.GName} {a : Addr} {b : Block} {m : Memory} {id : String} {v : Value}
  (old : m.IntSlot id a b) (live : b.phase = Phase.live) {w : Value} (typed : Logic.Indexed.Shape Ty.int w) :
  ∃ mid out,
    m.changeScalar id Memory.ScalarAction.reuse = Except.ok (mid, a) ∧
      mid.initScalar a w = Except.ok out ∧
        (Logic.Indexed.heap γ m ∗ Logic.Indexed.cell γ a b.generation Ty.int Phase.live v ⊢
            |==> (Logic.Indexed.heap γ out ∗ Logic.Indexed.cell γ a (b.generation + 1) Ty.int Phase.live w)) ∧
          (Logic.Indexed.heap γ out ∗ Logic.Indexed.cell γ a b.generation Ty.int Phase.live v ⊢ False)

Theseus.Logic.Indexed.eval_read {p : Program} {m : Memory} {a : Addr} {b : Block} {t : Ty} {i : Info} {g : Nat}
  {w : Value} {l : Expr} (e : Logic.Eval p l m (Value.loc a) m) (h : Logic.Indexed.Slot m a b g t Phase.live w)
  (readable : w ≠ Value.uninit) : Logic.Eval p (Expr.cast i "LValueToRValue" l) m w m

Theseus.Logic.Indexed.eval_assign {p : Program} {m : Memory} {a : Addr} {b : Block} {t : Ty} {i : Info} {g : Nat}
  {v w : Value} {l r : Expr} (hr : Logic.Eval p r m v m) (hl : Logic.Eval p l m (Value.loc a) m)
  (h : Logic.Indexed.Slot m a b g t Phase.live w) :
  Logic.Eval p (Expr.binary i "=" l r) m (Value.loc a) (Logic.Indexed.put m a b v)

Theseus.Logic.Indexed.Rule.use {p : Program} {m : Memory} {γ : Iris.GName} {s : State} {P : Logic.Assertion}
  {Q : Logic.Ensures} {k : Code} {vs : Stack} {hist : Logic.Word} {post : Logic.Post}
  (rule : Logic.Indexed.Rule γ p s m P k vs Q)
  (next :
    ∀ (e : Logic.Exit) (out : Memory) (ev : Logic.Word),
      Logic.Indexed.heap γ out ∗ Q e out ev ⊢ Logic.wp p (Logic.resume k vs e out) (hist ++ ev) post) :
  Logic.Indexed.heap γ m ∗ P ⊢ Logic.wp p s hist post

Theseus.Logic.Indexed.Rule.frame {p : Program} {m : Memory} {γ : Iris.GName} {s : State} {P : Logic.Assertion}
  {Q : Logic.Ensures} {k : Code} {vs : Stack} (rule : Logic.Indexed.Rule γ p s m P k vs Q) (F : Logic.Assertion) :
  Logic.Indexed.Rule γ p s m iprop(P ∗ F) k vs fun e out ev => iprop(Q e out ev ∗ F)

Theseus.Logic.Indexed.Rule.consequence {p : Program} {m : Memory} {γ : Iris.GName} {s : State} {P P' : Logic.Assertion}
  {Q Q' : Logic.Ensures} {k : Code} {vs : Stack} (rule : Logic.Indexed.Rule γ p s m P k vs Q) (pre : P' ⊢ P)
  (post' : ∀ (e : Logic.Exit) (out : Memory) (ev : Logic.Word), Q e out ev ⊢ Q' e out ev) :
  Logic.Indexed.Rule γ p s m P' k vs Q'

Theseus.Logic.Indexed.Rule.inspect {p : Program} {m : Memory} {γ : Iris.GName} {s : State} {P : Logic.Assertion}
  {Q : Logic.Ensures} {k : Code} {vs : Stack} {φ : Prop} (read : Logic.Indexed.heap γ m ∗ P ⊢ ⌜φ⌝)
  (proof : φ → Logic.Indexed.Rule γ p s m P k vs Q) : Logic.Indexed.Rule γ p s m P k vs Q

Theseus.Logic.Indexed.Rule.lift {p : Program} {m out : Memory} {γ : Iris.GName} {s : State} {P : Logic.Assertion}
  {Q : Logic.Ensures} {k : Code} {vs : Stack} {word : Logic.Word} {exit : Logic.Exit}
  (path : Logic.Segment p s (Logic.resume k vs exit out) word)
  (step : Logic.Indexed.heap γ m ∗ P ⊢ |==> (Logic.Indexed.heap γ out ∗ Q exit out word)) :
  Logic.Indexed.Rule γ p s m P k vs Q

Theseus.Logic.Indexed.Expression.read {p : Program} {m : Memory} {a : Addr} {t : Ty} {i : Info} {g : Nat} {w : Value}
  {l : Expr} {γ : Iris.GName} (arg : Logic.Eval p l m (Value.loc a) m) (readable : w ≠ Value.uninit) :
  Logic.Indexed.Expression γ p (Expr.cast i "LValueToRValue" l) m (Logic.Indexed.cell γ a g t Phase.live w)
    fun e out ev => iprop(⌜e = Logic.Exit.value w ∧ out = m ∧ ev = []⌝ ∗ Logic.Indexed.cell γ a g t Phase.live w)

Theseus.Logic.Indexed.Expression.assign {p : Program} {m : Memory} {a : Addr} {t : Ty} {i : Info} {g : Nat}
  {v w : Value} {l r : Expr} {γ : Iris.GName} (rhs : Logic.Eval p r m v m) (lhs : Logic.Eval p l m (Value.loc a) m)
  (typed : Logic.Indexed.Shape t v) :
  Logic.Indexed.Expression γ p (Expr.binary i "=" l r) m (Logic.Indexed.cell γ a g t Phase.live w) fun e out ev =>
    iprop(⌜e = Logic.Exit.value (Value.loc a) ∧ m.write (Value.loc a) v = Except.ok out ∧ ev = []⌝ ∗
        Logic.Indexed.cell γ a g t Phase.live v)

Theseus.Logic.Indexed.inspect {P Q R : Logic.Assertion} {φ : Prop} (read : P ⊢ ⌜φ⌝) (proof : φ → P ∗ R ⊢ Q) : P ∗ R ⊢ Q

Theseus.Logic.Indexed.wp_call2 {p : Program} {m : Memory} {P : Logic.Assertion} {k : Code} {vs : Stack} {w : Logic.Word}
  {Φ : Logic.Post} {i : Info} {f : String} {a b : Expr} {x y : Value} (left : Logic.Eval p a m x m)
  (right : Logic.Eval p b m y m)
  (invoke :
    ∀ (order : List Nat) (args : Stack),
      gather order args = ([x, y], vs) → P ⊢ Logic.wp p (State.live (Instr.invoke i f order :: k) args m) w Φ) :
  P ⊢ Logic.wp p (State.live (Instr.eval (Expr.call i f [a, b]) :: k) vs m) w Φ

Theseus.Logic.Indexed.wp_iteration {p : Program} {m out : Memory} {P : Logic.Assertion} {k : Code} {vs : Stack}
  {w : Logic.Word} {Φ : Logic.Post} {test : Expr} {body : Stmt} (step : Logic.Exec p body m out)
  (next : P ⊢ Logic.wp p (State.live (loopTest test body Stmt.skip ++ k) vs out) w Φ) :
  P ⊢ Logic.wp p (State.live (loopBody test body Stmt.skip ++ k) vs m) w Φ

Theseus.Logic.Indexed.wp_while {p : Program} {m : Memory} {P : Logic.Assertion} {k : Code} {vs : Stack} {w : Logic.Word}
  {Φ : Logic.Post} {test : Expr} {body : Stmt} {n : Nat} (I : Nat → Memory → Logic.Assertion → Prop)
  (guard :
    ∀ (r : Nat) (cur : Memory) (H : Logic.Assertion), I r cur H → Logic.Eval p test cur (boolean (decide (0 < r))) cur)
  (exit : ∀ (cur : Memory) (H : Logic.Assertion), I 0 cur H → H ⊢ Logic.wp p (State.live k vs cur) w Φ)
  (step :
    ∀ (r : Nat) (cur : Memory) (H : Logic.Assertion),
      I (r + 1) cur H →
        (∀ (after : Memory) (H' : Logic.Assertion),
            I r after H' → H' ⊢ Logic.wp p (State.live (loopTest test body Stmt.skip ++ k) vs after) w Φ) →
          H ⊢ Logic.wp p (State.live (loopBody test body Stmt.skip ++ k) vs cur) w Φ)
  (start : I n m P) : P ⊢ Logic.wp p (State.live (Instr.exec (Stmt.loop test body Stmt.skip true) :: k) vs m) w Φ
```

## Subscripts, slices and array ownership

```lean
Theseus.Logic.Indexed.eval_subscript {p : Program} {m : Memory} {a : Addr} {b : Block} {g j : Nat} {w : Value}
  {info : Info} {l r : Expr} (ptr : Logic.Eval p l m (Value.ptr a) m) (idx : Logic.Eval p r m (Value.num ↑j) m)
  (cell : Logic.Indexed.Slot m { block := a.block, index := a.index + j } b g Ty.int Phase.live w)
  (scalar : b.elements = none) :
  Logic.Eval p (Expr.binary info "[]" l r) m (Value.loc { block := a.block, index := a.index + j }) m

Theseus.Logic.Indexed.exec_decl_cast {p : Program} {m : Memory} {a : Addr} {info : Info} {l : Expr} {mid out : Memory}
  {id cast : String} {v : Value} (reserve : m.reserveLocal { id := id, ty := Ty.int } = Except.ok (mid, a))
  (read : Logic.Eval p (Expr.cast info cast l) mid v mid) (init : mid.initScalar a v = Except.ok out) :
  Logic.Exec p (Stmt.seq [Stmt.decl { id := id, ty := Ty.int } (Expr.cast info cast l)]) m out

Theseus.Logic.Indexed.Range.sub {a : Addr} {i j n : Nat} {m : Memory} (r : Logic.Indexed.Range m a n) (h : i + j ≤ n) :
  Logic.Indexed.Range m (Logic.Indexed.advance a i) j

Theseus.Logic.Indexed.Range.offset {a : Addr} {i n : Nat} {m : Memory} (r : Logic.Indexed.Range m a n) (le : i ≤ n) :
  m.offset (Value.ptr a) ↑i = Except.ok (Value.ptr (Logic.Indexed.advance a i))

Theseus.Logic.Indexed.Range.one_past {a : Addr} {n : Nat} {m : Memory} (r : Logic.Indexed.Range m a n) :
  m.offset (Value.ptr a) ↑n = Except.ok (Value.ptr (Logic.Indexed.advance a n))

Theseus.Logic.Indexed.past_end {a : Addr} {n : Nat} {m : Memory} {b : Block} (nz : a.block ≠ 0)
  (hb : m.blocks[a.block]? = some (some b)) (endOfBlock : a.index + n = b.size) :
  m.load (Value.loc (Logic.Indexed.advance a n)) = Except.error (Fault.ub "out-of-bounds access")

Theseus.Logic.Indexed.slice.empty {γ : Iris.GName} {a : Addr} {g : Nat} : Logic.Indexed.slice γ a g [] = iprop(emp)

Theseus.Logic.Indexed.slice.singleton {γ : Iris.GName} {a : Addr} {g : Nat} {x : Int} :
  Logic.Indexed.slice γ a g [x] ⊣⊢ Logic.Indexed.integer γ a g x

Theseus.Logic.Indexed.slice.split {γ : Iris.GName} {a : Addr} {g : Nat} (xs ys : List Int) :
  Logic.Indexed.slice γ a g (xs ++ ys) ⊢
    Logic.Indexed.slice γ a g xs ∗ Logic.Indexed.slice γ (Logic.Indexed.advance a xs.length) g ys

Theseus.Logic.Indexed.slice.join {γ : Iris.GName} {a : Addr} {g : Nat} (xs ys : List Int) :
  Logic.Indexed.slice γ a g xs ∗ Logic.Indexed.slice γ (Logic.Indexed.advance a xs.length) g ys ⊢
    Logic.Indexed.slice γ a g (xs ++ ys)

Theseus.Logic.Indexed.slice.focus {γ : Iris.GName} {a : Addr} {g i : Nat} {xs : List Int} {x : Int}
  (atIndex : xs[i]? = some x) :
  Logic.Indexed.slice γ a g xs ⊢
    Logic.Indexed.integer γ (Logic.Indexed.advance a i) g x ∗
      ∀ y, Logic.Indexed.integer γ (Logic.Indexed.advance a i) g y -∗ Logic.Indexed.slice γ a g (xs.set i y)

Theseus.Logic.Indexed.slice.lookup {γ : Iris.GName} {a : Addr} {g i : Nat} {m : Memory} {xs : List Int} {x : Int}
  (atIndex : xs[i]? = some x) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ a g xs ⊢
    ⌜∃ b, Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g Ty.int Phase.live (Value.num x)⌝

Theseus.Logic.Indexed.slice.atBlock {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {g i : Nat} {xs : List Int}
  {x : Int} (atIndex : xs[i]? = some x) (block : m.blocks[a.block]? = some (some b)) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ a g xs ⊢
    ⌜Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g Ty.int Phase.live (Value.num x)⌝

Theseus.Logic.Indexed.slice.exchange {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {g i j : Nat} {xs : List Int}
  {x y : Int} (hx : xs[i]? = some x) (hy : xs[j]? = some y) (ne : i ≠ j)
  (left : Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g Ty.int Phase.live (Value.num x))
  (right : Logic.Indexed.Slot m (Logic.Indexed.advance a j) b g Ty.int Phase.live (Value.num y)) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ a g xs ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.exchange m a b i j x y) ∗ Logic.Indexed.slice γ a g ((xs.set i y).set j x))

Theseus.Logic.Indexed.slice.disjoint {γ : Iris.GName} {a d : Addr} {g g' i j : Nat} {xs ys : List Int}
  (hi : i < xs.length) (hj : j < ys.length) :
  Logic.Indexed.slice γ a g xs ∗ Logic.Indexed.slice γ d g' ys ⊢ ⌜Logic.Indexed.advance a i ≠ Logic.Indexed.advance d j⌝

Theseus.Logic.Indexed.slice.update {γ : Iris.GName} {a : Addr} {g i : Nat} {m : Memory} {b : Block} {xs : List Int}
  {x : Int} (atIndex : xs[i]? = some x)
  (h : Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g Ty.int Phase.live (Value.num x)) (y : Int) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ a g xs ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.put m (Logic.Indexed.advance a i) b (Value.num y)) ∗
        Logic.Indexed.slice γ a g (xs.set i y))

Theseus.Logic.Indexed.fresh_array {γ : Iris.GName} {m out : Memory} {j g : Nat} {b : Block} {kind : Storage}
  {xs : List Int} (fresh : m.blocks[j]? = none) (alloc : Logic.Indexed.Allocation out j b kind Ty.int xs.length)
  (contents :
    ∀ (i : Nat) (x : Int),
      xs[i]? = some x → Logic.Indexed.Slot out { block := j, index := i } b g Ty.int Phase.live (Value.num x))
  (pres : ∀ (k : Nat) (c : Block), m.blocks[k]? = some (some c) → out.blocks[k]? = some (some c))
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Logic.Indexed.owner γ j kind Ty.int xs.length ∗ Logic.Indexed.slice γ { block := j } g xs)

Theseus.Logic.Indexed.retire_array {γ : Iris.GName} {m out : Memory} {j g : Nat} {b : Block} {kind : Storage}
  {xs : List Int} (alloc : Logic.Indexed.Allocation m j b kind Ty.int xs.length)
  (_released : out.blocks[j]? = some none) (pres : ∀ (k : Nat), k ≠ j → out.blocks[k]? = m.blocks[k]?)
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.owner γ j kind Ty.int xs.length ∗ Logic.Indexed.slice γ { block := j } g xs ⊢
    |==> Logic.Indexed.heap γ out

Theseus.Logic.Indexed.Automatic.Site.execute {s : Logic.Indexed.Automatic.Site} {xs : List Int} {p : Program}
  {loc : String} {pos : Nat → String} (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2 ^ 31)
  (size : xs.length < 2 ^ 32) (positive : 0 < xs.length) (fits : ∀ (z : Int), z ∈ xs → Logic.Fits z) :
  Logic.Exec p (Logic.Indexed.Automatic.Site.statement s.id loc pos xs) s.before (s.after xs)

Theseus.Logic.Indexed.Automatic.Site.allocation {s : Logic.Indexed.Automatic.Site} (nz : s.blocks.size ≠ 0)
  (xs : List Int) :
  Logic.Indexed.Allocation (s.after xs) s.blocks.size (Logic.Indexed.Automatic.Site.result xs) Storage.auto Ty.int
    xs.length

Theseus.Logic.Indexed.Automatic.Site.slot {s : Logic.Indexed.Automatic.Site} {x : Int} {xs : List Int} {i : Nat}
  (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) (h : xs[i]? = some x) :
  Logic.Indexed.Slot (s.after xs) { block := s.blocks.size, index := i } (Logic.Indexed.Automatic.Site.result xs) 0
    Ty.int Phase.live (Value.num x)
```

## Live scalar regions and dynamic storage

```lean
Theseus.Logic.Indexed.region.split {γ : Iris.GName} {a : Addr} {g : Nat} {t : Ty} (vs ys : List Value) :
  Logic.Indexed.region γ a g t (vs ++ ys) ⊢
    Logic.Indexed.region γ a g t vs ∗ Logic.Indexed.region γ (Logic.Indexed.advance a vs.length) g t ys

Theseus.Logic.Indexed.region.join {γ : Iris.GName} {a : Addr} {g : Nat} {t : Ty} (vs ys : List Value) :
  Logic.Indexed.region γ a g t vs ∗ Logic.Indexed.region γ (Logic.Indexed.advance a vs.length) g t ys ⊢
    Logic.Indexed.region γ a g t (vs ++ ys)

Theseus.Logic.Indexed.region.focus {γ : Iris.GName} {a : Addr} {g i : Nat} {vs : List Value} {t : Ty} {x : Value}
  (atIndex : vs[i]? = some x) :
  Logic.Indexed.region γ a g t vs ⊢
    Logic.Indexed.cell γ (Logic.Indexed.advance a i) g t Phase.live x ∗
      ∀ y,
        Logic.Indexed.cell γ (Logic.Indexed.advance a i) g t Phase.live y -∗ Logic.Indexed.region γ a g t (vs.set i y)

Theseus.Logic.Indexed.region.numbers {γ : Iris.GName} {a : Addr} {g : Nat} (ys : List Int) :
  Logic.Indexed.region γ a g Ty.int (List.map Value.num ys) = Logic.Indexed.slice γ a g ys

Theseus.Logic.Indexed.fresh_region {γ : Iris.GName} {m out : Memory} {j g : Nat} {b : Block} {kind : Storage} {t : Ty}
  {vs : List Value} (fresh : m.blocks[j]? = none) (alloc : Logic.Indexed.Allocation out j b kind t vs.length)
  (contents :
    ∀ (i : Nat) (x : Value), vs[i]? = some x → Logic.Indexed.Slot out { block := j, index := i } b g t Phase.live x)
  (pres : ∀ (k : Nat) (c : Block), m.blocks[k]? = some (some c) → out.blocks[k]? = some (some c))
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Logic.Indexed.owner γ j kind t vs.length ∗ Logic.Indexed.region γ { block := j } g t vs)

Theseus.Logic.Indexed.retire_region {γ : Iris.GName} {m out : Memory} {j g : Nat} {b : Block} {kind : Storage} {t : Ty}
  {vs : List Value} (alloc : Logic.Indexed.Allocation m j b kind t vs.length) (_released : out.blocks[j]? = some none)
  (pres : ∀ (k : Nat), k ≠ j → out.blocks[k]? = m.blocks[k]?) (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.owner γ j kind t vs.length ∗ Logic.Indexed.region γ { block := j } g t vs ⊢
    |==> Logic.Indexed.heap γ out

Theseus.Logic.Indexed.stale_owner {γ : Iris.GName} {m : Memory} {j : Nat} {kind : Storage} {t : Ty} {n : Nat}
  (dead : m.blocks[j]? = some none) : Logic.Indexed.heap γ m ∗ Logic.Indexed.owner γ j kind t n ⊢ False

Theseus.Logic.Indexed.borrow_cannot_free {m out : Memory} {j : Nat} {kind : Storage} {t : Ty} {dead : Memory} {n : Nat}
  {P : Iris.GName → Logic.Assertion}
  (issue :
    ∀ (γ : Iris.GName),
      Logic.Indexed.heap γ m ⊢ |==> (Logic.Indexed.heap γ out ∗ Logic.Indexed.owner γ j kind t n ∗ P γ))
  (gone : dead.blocks[j]? = some none) :
  ¬∀ (γ : Iris.GName), Logic.Indexed.heap γ out ∗ P γ ⊢ |==> Logic.Indexed.heap γ dead

Theseus.Library.Dynamic.Plain.update {b : Block} (h : Library.Dynamic.Plain b) (cells : Std.TreeMap Nat Value compare) :
  Library.Dynamic.Plain
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := cells, scalarPrefix := b.scalarPrefix,
      variants := b.variants, fields := b.fields, position := b.position, destructor := b.destructor,
      recordBytes := b.recordBytes, elements := b.elements, pending := b.pending, arraySite := b.arraySite,
      rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot, zeroed := b.zeroed }

Theseus.Library.Dynamic.Plain.expire {m : Memory} {j : Nat} {b : Block} (h : Library.Dynamic.Plain b)
  (present : m.blocks[j]? = some (some b)) : m.expire j = Library.Dynamic.released m j

Theseus.Library.Dynamic.installed (m : Memory) (b : Block) :
  (Library.Dynamic.install m b).blocks[m.blocks.size]? = some (some b)

Theseus.Library.Dynamic.Allocated.size {m out : Memory} {arr : Bool} {n : Nat} {xs : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n xs) : out.blocks.size = m.blocks.size + 1

Theseus.Library.Dynamic.Allocated.prior {m out : Memory} {arr : Bool} {n : Nat} {xs : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n xs) (k : Nat) (lt : k < m.blocks.size) : out.blocks[k]? = m.blocks[k]?

Theseus.Library.Dynamic.Allocated.preserve {m out : Memory} {arr : Bool} {n : Nat} {xs : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n xs) (k : Nat) (b : Block) (atBlock : m.blocks[k]? = some (some b)) :
  out.blocks[k]? = some (some b)

Theseus.Library.Dynamic.Allocated.range {m out : Memory} {arr : Bool} {n : Nat} {xs : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n xs) : Logic.Indexed.Range out (Library.Dynamic.addr m) n

Theseus.Library.Dynamic.Allocated.end_pointer {m out : Memory} {arr : Bool} {n : Nat} {xs : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n xs) :
  out.load (Value.loc (Logic.Indexed.advance (Library.Dynamic.addr m) n)) =
    Except.error (Fault.ub "out-of-bounds access")

Theseus.Library.Dynamic.released_at {m : Memory} {j : Nat} {b : Block} (present : m.blocks[j]? = some (some b)) :
  (Library.Dynamic.released m j).blocks[j]? = some none

Theseus.Library.Dynamic.released_other {j : Nat} (m : Memory) {k : Nat} (ne : k ≠ j) :
  (Library.Dynamic.released m j).blocks[k]? = m.blocks[k]?

Theseus.Library.Dynamic.released_size (m : Memory) (j : Nat) :
  (Library.Dynamic.released m j).blocks.size = m.blocks.size

Theseus.Library.Dynamic.released_stale {m : Memory} {j : Nat} {b : Block} (nz : j ≠ 0)
  (present : m.blocks[j]? = some (some b)) (i : Nat) :
  (Library.Dynamic.released m j).load (Value.loc { block := j, index := i }) =
    Except.error (Fault.ub "object outside its lifetime")

Theseus.Library.Dynamic.uninit_allocated {m : Memory} (arr : Bool) (n : Nat) (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  Library.Dynamic.Allocated m (Library.Dynamic.install m (Library.Dynamic.uninit arr n)) arr n none

Theseus.Library.Dynamic.scalar_allocated {m : Memory} (x : Int) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
  Library.Dynamic.Allocated m (Library.Dynamic.install m (Library.Dynamic.scalar x)) false 1 (some [x])

Theseus.Library.Dynamic.new_scalar {m : Memory} {i : Info} {e : Expr} {x : Int} {p : Program} (type : i.ty = Ty.int.ptr)
  (arg : Logic.Eval p e m (Value.num x) m) (room : m.blocks.size < 2 ^ 31) :
  Logic.Eval p (Expr.newObj i none (some e)) m (Value.ptr (Library.Dynamic.addr m))
    (Library.Dynamic.install m (Library.Dynamic.scalar x))

Theseus.Library.Dynamic.new_scalar_uninit {m : Memory} {i : Info} {p : Program} (type : i.ty = Ty.int.ptr)
  (room : m.blocks.size < 2 ^ 31) :
  Logic.Eval p (Expr.newObj i none none) m (Value.ptr (Library.Dynamic.addr m))
    (Library.Dynamic.install m (Library.Dynamic.uninit false 1))

Theseus.Library.Dynamic.Normal.enter {k : Code} (normal : Library.Dynamic.Normal k) (vs : Stack) (m : Memory) :
  enterUnwind (State.live k vs m) = State.live k vs m

Theseus.Library.Dynamic.new_uninit {m : Memory} {i : Info} {e : Expr} {n : Nat} {p : Program} {k : Code} {vs : Stack}
  (type : i.ty = Ty.int.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m) (room : m.blocks.size < 2 ^ 31)
  (size : n < 2 ^ 32) (normal : Library.Dynamic.Normal k) :
  Logic.To p (State.live (Instr.eval (Expr.newObj i (some e) none) :: k) vs m)
    (State.live k (Value.ptr (Library.Dynamic.addr m) :: vs)
      (Library.Dynamic.install m (Library.Dynamic.uninit true n)))

Theseus.Library.Dynamic.Clauses.length {es : List Expr} {xs : List Int} {p : Program}
  (h : Library.Dynamic.Clauses p es xs) : es.length = xs.length

Theseus.Library.Dynamic.Clauses.literals {xs : List Int} {p : Program} (pos : Nat → String) (j : Nat)
  (fits : ∀ (z : Int), z ∈ xs → Logic.Fits z) :
  Library.Dynamic.Clauses p (Logic.Indexed.Automatic.Site.literals pos j xs) xs

Theseus.Library.Dynamic.values_length {xs : List Int} {n : Nat} (space : xs.length ≤ n) :
  (Library.Dynamic.values n xs).length = n

Theseus.Library.Dynamic.array_allocated {m : Memory} {xs : List Int} {n : Nat} (space : xs.length ≤ n)
  (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
  Library.Dynamic.Allocated m (Library.Dynamic.install m (Library.Dynamic.array n xs)) true n
    (some (Library.Dynamic.values n xs))

Theseus.Library.Dynamic.reserve {m : Memory} {n : Nat} (scope : Library.Dynamic.Scoped m)
  (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  m.reserveScalarArray Ty.int n =
    Except.ok (Library.Dynamic.staged m (Library.Dynamic.building n 0 ∅), Library.Dynamic.addr m)

Theseus.Library.Dynamic.store {m : Memory} {n j : Nat} {x : Int} {cells : Logic.Indexed.Automatic.Map}
  (nz : m.blocks.size ≠ 0) (lt : j < n) :
  (Library.Dynamic.staged m (Library.Dynamic.building n j cells)).initItem { block := m.blocks.size, index := j }
      (Value.num x) =
    Except.ok (Library.Dynamic.staged m (Library.Dynamic.building n (j + 1) (Std.TreeMap.insert cells j (Value.num x))))

Theseus.Library.Dynamic.finish {m : Memory} {n j : Nat} {cells : Logic.Indexed.Automatic.Map} (nz : m.blocks.size ≠ 0)
  (le : j ≤ n) :
  (Library.Dynamic.staged m (Library.Dynamic.building n j cells)).fillScalarTail (Library.Dynamic.addr m) j
      (Value.num 0) =
    Except.ok (Library.Dynamic.staged m (Library.Dynamic.complete n j cells))

Theseus.Library.Dynamic.publish {m : Memory} {n j : Nat} {cells : Logic.Indexed.Automatic.Map}
  (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0) :
  (Library.Dynamic.staged m (Library.Dynamic.complete n j cells)).releaseScalarArray (Library.Dynamic.addr m) =
    Except.ok (Library.Dynamic.install m (Library.Dynamic.complete n j cells))

Theseus.Library.Dynamic.Clauses.items {m : Memory} {es : List Expr} {xs : List Int} {n j : Nat} {p : Program}
  {cells : Logic.Indexed.Automatic.Map} (clauses : Library.Dynamic.Clauses p es xs) (nz : m.blocks.size ≠ 0)
  (space : j + xs.length ≤ n) (i : Info) (k : Code) (vs : Stack) :
  Logic.To p
    (State.live (scalarItems i (Library.Dynamic.addr m) Ty.int j es k) vs
      (Library.Dynamic.staged m (Library.Dynamic.building n j cells)))
    (State.live k vs
      (Library.Dynamic.staged m
        (Library.Dynamic.complete n (j + xs.length) (Logic.Indexed.Automatic.Site.initialized j cells xs))))

Theseus.Library.Dynamic.new_array {m : Memory} {i ai : Info} {e : Expr} {es : List Expr} {xs : List Int} {n t : Nat}
  {p : Program} (type : i.ty = Ty.int.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m) (elem : ai.ty = Ty.int.array t)
  (clauses : Library.Dynamic.Clauses p es xs) (space : xs.length ≤ n) (scope : Library.Dynamic.Scoped m)
  (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  Logic.Eval p (Expr.newObj i (some e) (some (Expr.initList ai es))) m (Value.ptr (Library.Dynamic.addr m))
    (Library.Dynamic.install m (Library.Dynamic.array n xs))

Theseus.Library.Dynamic.length_exception {m : Memory} (room : m.blocks.size < 2 ^ 31) :
  m.newLengthException =
    Except.ok (Library.Dynamic.install m Library.Dynamic.exceptionBlock, Value.loc (Library.Dynamic.addr m))

Theseus.Library.Dynamic.invalid_length {m : Memory} {p : Program} {i : Info} {bound : Expr} {init : Option Expr}
  {request : ArrayRequest} {z : Int} {k : Code} {vs : Stack} (value : Logic.Eval p bound m (Value.num z) m)
  (checkedInit : arrayRequest i init = Except.ok request) (short : z < ↑request.count) (rt : m.constantFloor = none)
  (room : m.blocks.size < 2 ^ 31) :
  Logic.To p (State.live (Instr.eval (Expr.newObj i (some bound) init) :: k) vs m)
    (enterUnwind
      (State.live (Instr.propagate (Library.Dynamic.exception m) :: k) vs
        (Library.Dynamic.install m Library.Dynamic.exceptionBlock)))

Theseus.Library.Dynamic.invalid_throws {m : Memory} {p : Program} {i : Info} {bound : Expr} {init : Option Expr}
  {request : ArrayRequest} {z : Int} {k : Code} {vs : Stack} (value : Logic.Eval p bound m (Value.num z) m)
  (checkedInit : arrayRequest i init = Except.ok request) (short : z < ↑request.count) (rt : m.constantFloor = none)
  (room : m.blocks.size < 2 ^ 31) (safe : ¬EscapesCleanup (Library.Dynamic.exception m) k) :
  Logic.To p (State.live (Instr.eval (Expr.newObj i (some bound) init) :: k) vs m)
    (State.live (Instr.propagate (Library.Dynamic.exception m) :: k) vs
      (Library.Dynamic.install m Library.Dynamic.exceptionBlock))

Theseus.Library.Dynamic.cutoff {m : Memory} {p : Program} {i : Info} {bound : Expr} {n : Nat} {k : Code} {vs : Stack}
  (type : i.ty = Ty.int.ptr) (value : Logic.Eval p bound m (Value.num ↑n) m)
  (limit : 2 ^ 32 ≤ n ∨ 2 ^ 31 ≤ m.blocks.size) :
  Logic.To p (State.live (Instr.eval (Expr.newObj i (some bound) none) :: k) vs m)
    (checked i (Except.error (Fault.unsupported "abstract allocation limit")))

Theseus.Library.Dynamic.rollback {m : Memory} {n : Nat} (scope : Library.Dynamic.Scoped m) (j : Nat)
  (cells : Logic.Indexed.Automatic.Map) :
  (Library.Dynamic.staged m (Library.Dynamic.building n j cells)).leave.blocks[m.blocks.size]? = some none

Theseus.Library.Dynamic.free {m : Memory} {j n : Nat} {b : Block} {arr : Bool} {i : Info} {p : Program} {k : Code}
  {vs : Stack} (a : Logic.Indexed.Allocation m j b (Storage.dynamic arr) Ty.int n) (plain : Library.Dynamic.Plain b)
  (single : arr = false → n = 1) :
  Logic.To p (State.live (Instr.free i arr :: k) (Value.ptr { block := j } :: vs) m)
    (State.live k (Value.unit :: vs) (Library.Dynamic.released m j))

Theseus.Library.Dynamic.delete {m start : Memory} {j n : Nat} {b : Block} {arr : Bool} {i : Info} {p : Program}
  {e : Expr} (ptr : Logic.Eval p e start (Value.ptr { block := j }) m)
  (a : Logic.Indexed.Allocation m j b (Storage.dynamic arr) Ty.int n) (plain : Library.Dynamic.Plain b)
  (single : arr = false → n = 1) : Logic.Eval p (Expr.deleteObj i arr e) start Value.unit (Library.Dynamic.released m j)

Theseus.Library.Dynamic.delete_null {m start : Memory} {arr : Bool} {i : Info} {p : Program} {e : Expr}
  (ptr : Logic.Eval p e start (Value.ptr Addr.null) m) : Logic.Eval p (Expr.deleteObj i arr e) start Value.unit m

Theseus.AllocationTrace.token_iff {m : Memory} {a : AllocationTrace.Token} {i : Nat} :
  AllocationTrace.token m i = some a ↔
    i = a.block ∧ ∃ b, m.blocks[i]? = some (some b) ∧ b.storage = Storage.dynamic a.array ∧ b.size = a.extent

Theseus.AllocationTrace.mem_iff {m : Memory} {a : AllocationTrace.Token} :
  a ∈ AllocationTrace.inventory m ↔ AllocationTrace.Present m a

Theseus.AllocationTrace.acquire_iff {m out : Memory} {a : AllocationTrace.Token} {k rest : Code} {vs ws : Stack} :
  AllocationTrace.Event.acquire a ∈ AllocationTrace.observe (State.live k vs m) (State.live rest ws out) ↔
    AllocationTrace.Present out a ∧ ¬AllocationTrace.Present m a

Theseus.AllocationTrace.release_iff {m out : Memory} {a : AllocationTrace.Token} {k rest : Code} {vs ws : Stack} :
  AllocationTrace.Event.release a ∈ AllocationTrace.observe (State.live k vs m) (State.live rest ws out) ↔
    AllocationTrace.Present m a ∧ ¬AllocationTrace.Present out a

Theseus.AllocationTrace.erasure {m : Memory} {a : AllocationTrace.Token} {o : Outcome} {k : Code} {vs : Stack} :
  ¬AllocationTrace.Event.release a ∈ AllocationTrace.observe (State.live k vs m) (State.final o)

Theseus.AllocationTrace.boundary_empty {m : Memory} {o : Outcome} {k : Code} {vs : Stack} :
  AllocationTrace.observe (State.live k vs m) (State.final o) = [AllocationTrace.Event.boundary []] ↔
    ∀ (a : AllocationTrace.Token), ¬AllocationTrace.Present m a

Theseus.AllocationTrace.Projection.reaches {p : Program} {mode : Policy} {s t : State} {w : List AllocationTrace.Event}
  (h : AllocationTrace.Projection p mode s w t) : Reaches p mode s t

Theseus.AllocationTrace.Projection.fixed {p : Program} {mode : Policy} {s t : State} {label : String}
  (h : step p s = some (label, t)) : AllocationTrace.Projection p mode s (AllocationTrace.observe s t) t

Theseus.AllocationTrace.projection_iff {p : Program} {mode : Policy} {s t : State} :
  Reaches p mode s t ↔ ∃ w, AllocationTrace.Projection p mode s w t

Theseus.Library.Reverse.Client.eval_plus {p : Program} {m : Memory} {id pos idx : String} {j n i : Nat} {ptr vr : Info}
  {cast : String} (base : Logic.Eval p (Expr.cast ptr cast (Expr.var vr id)) m (Value.ptr { block := j }) m)
  (r : Logic.Indexed.Range m { block := j } n) (bound : i ≤ n) (fits : i ≤ 2147483647) :
  Logic.Eval p
    (Expr.binary { ty := Ty.int.ptr, cat := Cat.prvalue, atLoc := pos } "+" (Expr.cast ptr cast (Expr.var vr id))
      (Library.Reverse.Client.atom idx ↑i))
    m (Value.ptr { block := j, index := i }) m

Theseus.Library.Reverse.Client.invoke_expr {p : Program} {m : Memory} {fn : String} {j g : Nat} {γ : Iris.GName}
  {k : Code} {vs : Stack} {post : Logic.Post} {R : Logic.Assertion} {left xs right : List Int} {i : Info}
  {arg len : Expr} (spec : Library.Reverse.Spec p fn)
  (base : Logic.Eval p arg m (Value.ptr { block := j, index := left.length }) m)
  (count : Logic.Eval p len m (Value.num ↑xs.length) m)
  (r : Logic.Indexed.Range m { block := j, index := left.length } xs.length) (fits : xs.length ≤ 2147483647)
  (room : m.blocks.size + Library.Reverse.cost xs.length ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Reverse.Restored m out { block := j, index := left.length } xs.length →
        Logic.Indexed.heap γ out ∗ Logic.Indexed.slice γ { block := j } g (left ++ xs.reverse ++ right) ∗ R ⊢
          Logic.wp p (State.live k vs out) [] post) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ { block := j } g (left ++ xs ++ right) ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Stmt.eval (Expr.call i fn [arg, len])) :: k) vs m) [] post

Theseus.Library.Dynamic.Clauses.prefix_items {m : Memory} {es : List Expr} {xs : List Int} {n j : Nat} {p : Program}
  {cells : Logic.Indexed.Automatic.Map} (clauses : Library.Dynamic.Clauses p es xs) (nz : m.blocks.size ≠ 0)
  (space : j + xs.length ≤ n) (i : Info) (tail : List Expr) (k : Code) (vs : Stack) :
  Logic.To p
    (State.live (scalarItems i (Library.Dynamic.addr m) Ty.int j (es ++ tail) k) vs
      (Library.Dynamic.staged m (Library.Dynamic.building n j cells)))
    (State.live (scalarItems i (Library.Dynamic.addr m) Ty.int (j + xs.length) tail k) vs
      (Library.Dynamic.staged m
        (Library.Dynamic.building n (j + xs.length) (Logic.Indexed.Automatic.Site.initialized j cells xs))))

Theseus.Library.Dynamic.begin_array {m : Memory} {i ai : Info} {e : Expr} {es : List Expr} {n t : Nat} {p : Program}
  (type : i.ty = Ty.int.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m) (elem : ai.ty = Ty.int.array t)
  (space : es.length ≤ n) (scope : Library.Dynamic.Scoped m) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32)
  (k : Code) (vs : Stack) :
  Logic.To p (State.live (Instr.eval (Expr.newObj i (some e) (some (Expr.initList ai es))) :: k) vs m)
    (State.live
      (scalarItems i (Library.Dynamic.addr m) Ty.int 0 es (Instr.publishArray i (Library.Dynamic.addr m) :: k)) vs
      (Library.Dynamic.staged m (Library.Dynamic.building n 0 ∅)))

Theseus.Library.Dynamic.Allocated.issue {γ : Iris.GName} {m out : Memory} {arr : Bool} {n : Nat} {xs : List Int}
  (h : Library.Dynamic.Allocated m out arr n (some xs)) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Logic.Indexed.owner γ m.blocks.size (Storage.dynamic arr) Ty.int n ∗
          Logic.Indexed.slice γ (Library.Dynamic.addr m) 0 xs)

Theseus.Library.Dynamic.Allocated.issue_uninit {γ : Iris.GName} {m out : Memory} {arr : Bool} {n : Nat}
  (h : Library.Dynamic.Allocated m out arr n none) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Logic.Indexed.owner γ m.blocks.size (Storage.dynamic arr) Ty.int n ∗
          Logic.Indexed.region γ (Library.Dynamic.addr m) 0 Ty.int (List.replicate n Value.uninit))

Theseus.Library.Dynamic.reclaim_region {γ : Iris.GName} {m : Memory} {arr : Bool} {j g : Nat} {b : Block}
  {vs : List Value} (a : Logic.Indexed.Allocation m j b (Storage.dynamic arr) Ty.int vs.length)
  (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ∗
      Logic.Indexed.owner γ j (Storage.dynamic arr) Ty.int vs.length ∗
        Logic.Indexed.region γ { block := j } g Ty.int vs ⊢
    |==> Logic.Indexed.heap γ (Library.Dynamic.released m j)

Theseus.Library.Dynamic.reclaim {γ : Iris.GName} {m : Memory} {arr : Bool} {j g : Nat} {b : Block} {xs : List Int}
  (a : Logic.Indexed.Allocation m j b (Storage.dynamic arr) Ty.int xs.length) (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ∗
      Logic.Indexed.owner γ j (Storage.dynamic arr) Ty.int xs.length ∗ Logic.Indexed.slice γ { block := j } g xs ⊢
    |==> Logic.Indexed.heap γ (Library.Dynamic.released m j)

Theseus.Library.Dynamic.Allocated.borrow_cannot_delete {m out : Memory} {arr : Bool} {n : Nat} {xs : List Int}
  (h : Library.Dynamic.Allocated m out arr n (some xs)) :
  ¬∀ (γ : Iris.GName),
      Logic.Indexed.heap γ out ∗ Logic.Indexed.slice γ (Library.Dynamic.addr m) 0 xs ⊢
        |==> Logic.Indexed.heap γ (Library.Dynamic.released out m.blocks.size)

Theseus.Library.Dynamic.Allocated.simple {m out : Memory} {n : Nat} {arr : Bool} {contents : Option (List Int)}
  (h : Library.Dynamic.Allocated m out arr n contents) : Library.Dynamic.Simple out m.blocks.size

Theseus.Library.Dynamic.Simple.transport {m out : Memory} {j cost : Nat} {W : Nat → Prop}
  (h : Library.Dynamic.Simple m j) (change : Logic.Indexed.Changes m out cost W) : Library.Dynamic.Simple out j

Theseus.Library.Dynamic.publish_rule {γ : Iris.GName} {m out : Memory} {p : Program} {e : Expr} {n : Nat} {arr : Bool}
  {k : Code} {vs : Stack} {contents : Option (List Int)}
  (path :
    Logic.To p (State.live (Instr.eval e :: k) vs m) (State.live k (Value.ptr (Library.Dynamic.addr m) :: vs) out))
  (h : Library.Dynamic.Allocated m out arr n contents) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval e :: k) vs m) m iprop(emp) k vs
    (Library.Dynamic.published γ m arr n contents)

Theseus.Library.Dynamic.new_scalar_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {v : Int}
  (type : i.ty = Ty.int.ptr) (arg : Logic.Eval p e m (Value.num v) m) (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (room : m.blocks.size < 2 ^ 31) :
  Logic.Indexed.Expression γ p (Expr.newObj i none (some e)) m iprop(emp)
    (Library.Dynamic.published γ m false 1 (some [v]))

Theseus.Library.Dynamic.new_scalar_uninit_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info}
  (type : i.ty = Ty.int.ptr) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (room : m.blocks.size < 2 ^ 31) :
  Logic.Indexed.Expression γ p (Expr.newObj i none none) m iprop(emp) (Library.Dynamic.published γ m false 1 none)

Theseus.Library.Dynamic.new_uninit_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {n : Nat}
  {k : Code} {vs : Stack} (type : i.ty = Ty.int.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m)
  (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32)
  (normal : Library.Dynamic.Normal k) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.newObj i (some e) none) :: k) vs m) m iprop(emp) k vs
    (Library.Dynamic.published γ m true n none)

Theseus.Library.Dynamic.new_array_rule {γ : Iris.GName} {m : Memory} {p : Program} {i ai : Info} {e : Expr}
  {es : List Expr} {n t : Nat} {xs : List Int} (type : i.ty = Ty.int.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m)
  (elem : ai.ty = Ty.int.array t) (clauses : Library.Dynamic.Clauses p es xs) (space : xs.length ≤ n)
  (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
  (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  Logic.Indexed.Expression γ p (Expr.newObj i (some e) (some (Expr.initList ai es))) m iprop(emp)
    (Library.Dynamic.published γ m true n (some (Library.Dynamic.values n xs)))

Theseus.Library.Dynamic.delete_region_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {j g : Nat}
  {arr : Bool} {slots : List Value} (ptr : Logic.Eval p e m (Value.ptr { block := j }) m)
  (plain : Library.Dynamic.Simple m j) (single : arr = false → slots.length = 1) :
  Logic.Indexed.Expression γ p (Expr.deleteObj i arr e) m
    iprop(Logic.Indexed.owner γ j (Storage.dynamic arr) Ty.int slots.length ∗
        Logic.Indexed.region γ { block := j } g Ty.int slots)
    (Library.Dynamic.freed m j)

Theseus.Library.Dynamic.delete_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {j g : Nat}
  {arr : Bool} {xs : List Int} (ptr : Logic.Eval p e m (Value.ptr { block := j }) m)
  (plain : Library.Dynamic.Simple m j) (single : arr = false → xs.length = 1) :
  Logic.Indexed.Expression γ p (Expr.deleteObj i arr e) m
    iprop(Logic.Indexed.owner γ j (Storage.dynamic arr) Ty.int xs.length ∗ Logic.Indexed.slice γ { block := j } g xs)
    (Library.Dynamic.freed m j)

Theseus.Library.Dynamic.delete_null_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {arr : Bool}
  (ptr : Logic.Eval p e m (Value.ptr Addr.null) m) :
  Logic.Indexed.Expression γ p (Expr.deleteObj i arr e) m iprop(emp) fun exit out events =>
    iprop(⌜exit = Logic.Exit.value Value.unit ∧ out = m ∧ events = []⌝)

Theseus.Library.Dynamic.invalid_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr} {v : Int}
  {init : Option Expr} {k : Code} {vs : Stack} {request : ArrayRequest} (value : Logic.Eval p e m (Value.num v) m)
  (checkedInit : arrayRequest i init = Except.ok request) (short : v < ↑request.count) (rt : m.constantFloor = none)
  (room : m.blocks.size < 2 ^ 31) (safe : ¬EscapesCleanup (Library.Dynamic.exception m) k) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.newObj i (some e) init) :: k) vs m) m iprop(emp) k vs
    fun exit out events =>
    iprop(⌜exit = Logic.Exit.raised (Library.Dynamic.exception m) ∧
          events = [] ∧
            out = Library.Dynamic.install m Library.Dynamic.exceptionBlock ∧
              out.blocks[m.blocks.size]? = some (some Library.Dynamic.exceptionBlock)⌝)

Theseus.Library.Dynamic.linked : Header.Linked Library.Dynamic.library Library.Dynamic.program

Theseus.Library.Dynamic.matching {p : Program} (link : Header.Linked Library.Dynamic.library p) :
  Library.Dynamic.source.Matches p

Theseus.Library.Dynamic.valid : Library.Dynamic.source.Valid

Theseus.Library.Dynamic.entry :
  Library.Dynamic.Client.Entry Library.Dynamic.program Library.Dynamic.layout Library.Dynamic.source.fn
    [7, 10, 20, 30, 9] 1 3 1

Theseus.Library.Dynamic.witness : OutcomeOf Library.Dynamic.program (Outcome.normal 30)
```

## Dynamic reverse and allocation histories

```lean
Theseus.Library.Reverse.Client.cleanup_regions {m : Memory} {γ : Iris.GName} {objects : Library.Reverse.Client.Locals}
  (h : Library.Reverse.Client.Footprint m (List.map Prod.fst objects)) :
  Logic.Indexed.heap γ m ∗ Library.Reverse.Client.regions γ objects ⊢
    |==> (Logic.Indexed.heap γ m.leave ∗ ⌜Library.Reverse.Client.Empty m.leave ∧ m.leave.scopes = [{ }]⌝)

Theseus.Library.Reverse.Client.finish_regions {m : Memory} {γ : Iris.GName} {p : Program} {answer : Int} {e : Expr}
  {objects : Library.Reverse.Client.Locals} (h : Library.Reverse.Client.Footprint m (List.map Prod.fst objects))
  (val : Logic.Eval p e m (Value.num answer) m) :
  Logic.Indexed.heap γ m ∗ Library.Reverse.Client.regions γ objects ⊢
    Logic.wp p (State.live (Library.Reverse.Client.code [Stmt.ret (some e)]) [] m) []
      (Library.Reverse.Client.result answer)

Theseus.AllocationTrace.record_sound {p : Program} {fuel : Nat} {s : State} {o : Outcome} {mode : Policy}
  (h : run p fuel s = some o) : AllocationTrace.Projection p mode s (AllocationTrace.record p fuel s) (State.final o)

Theseus.AllocationTrace.array_witness {p : Program} {fuel : Nat} {s : State} {o : Outcome} {mode : Policy} {n : Nat}
  (h : run p fuel s = some o) (events : AllocationTrace.oneArray n (AllocationTrace.record p fuel s) = true) :
  ∃ j,
    AllocationTrace.Projection p mode s
      [AllocationTrace.Event.acquire { block := j, array := true, extent := n },
        AllocationTrace.Event.release { block := j, array := true, extent := n }, AllocationTrace.Event.boundary []]
      (State.final o)

Theseus.Library.Execution.completed {p : Program} {n : Int} (fuel : Nat)
  (ok : Library.Execution.result p fuel = some n) : run p fuel (initial p) = some (Outcome.normal n)

Theseus.Library.Dynamic.Client.execute {d : Library.Dynamic.Client.Layout} {p : Program} {xs : List Int}
  (bound : xs.length ≤ 2147483647) (fits : ∀ (z : Int), z ∈ xs → Logic.Fits z) :
  Logic.Exec p (d.beginArray xs) { }.enter (d.ready xs)

Theseus.Library.Dynamic.Client.allocated (d : Library.Dynamic.Client.Layout) (xs : List Int) :
  Library.Dynamic.Allocated d.localOnly (d.ready xs) true xs.length (some xs)

Theseus.Library.Dynamic.Client.ready (d : Library.Dynamic.Client.Layout) (xs : List Int) :
  Library.Dynamic.Client.Context d xs.length (d.ready xs)

Theseus.Library.Dynamic.Client.issue {d : Library.Dynamic.Client.Layout} {xs : List Int} {γ : Iris.GName} :
  Logic.Indexed.heap γ { } ⊢
    |==>
      (Logic.Indexed.heap γ (d.ready xs) ∗
        Logic.Indexed.slice γ Library.Dynamic.Client.base 0 xs ∗ Library.Dynamic.Client.held γ xs.length)

Theseus.Library.Dynamic.Client.Context.range {d : Library.Dynamic.Client.Layout} {m : Memory} {n : Nat}
  (h : Library.Dynamic.Client.Context d n m) : Logic.Indexed.Range m Library.Dynamic.Client.base n

Theseus.Library.Dynamic.Client.Context.offset {d : Library.Dynamic.Client.Layout} {m : Memory} {p : Program}
  {n start : Nat} (h : Library.Dynamic.Client.Context d n m) (le : start ≤ n) (fits : start ≤ 2147483647) :
  Logic.Eval p (d.offset start) m (Value.ptr { block := 2, index := start }) m

Theseus.Library.Dynamic.Client.Context.restored {d : Library.Dynamic.Client.Layout} {m out : Memory} {n i count : Nat}
  (h : Library.Dynamic.Client.Context d n m) (r : Library.Reverse.Restored m out { block := 2, index := i } count) :
  Library.Dynamic.Client.Context d n out

Theseus.Library.Dynamic.Client.start {d : Library.Dynamic.Client.Layout} {p : Program} {xs : List Int} {answer : Int}
  {ss : List Stmt}
  (entry : initial p = State.live [Instr.exec (Stmt.block (d.beginArray xs :: ss)), Instr.endCall "main" Ty.int] [] { })
  (bound : xs.length ≤ 2147483647) (fits : ∀ (z : Int), z ∈ xs → Logic.Fits z)
  (next :
    ∀ (γ : Iris.GName),
      Logic.Indexed.heap γ (d.ready xs) ∗
          Logic.Indexed.slice γ Library.Dynamic.Client.base 0 xs ∗ Library.Dynamic.Client.held γ xs.length ⊢
        Logic.wp p (State.live (Library.Reverse.Client.code ss) [] (d.ready xs)) []
          (Library.Reverse.Client.result answer)) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Dynamic.Client.invoke {d : Library.Dynamic.Client.Layout} {p : Program} {xs left right : List Int}
  {γ : Iris.GName} {fn : String} {k : Code} {post : Logic.Post} (spec : Library.Reverse.Spec p fn)
  (bound : (left ++ xs ++ right).length ≤ 2147483647)
  (next :
    ∀ (out : Memory),
      Library.Dynamic.Client.Context d (left ++ xs.reverse ++ right).length out →
        out.blocks.size < 2 ^ 31 →
          Logic.Indexed.heap γ out ∗
              Logic.Indexed.slice γ Library.Dynamic.Client.base 0 (left ++ xs.reverse ++ right) ∗
                Library.Dynamic.Client.held γ (left ++ xs.reverse ++ right).length ⊢
            Logic.wp p (State.live k [] out) [] post) :
  Logic.Indexed.heap γ (d.ready (left ++ xs ++ right)) ∗
      Logic.Indexed.slice γ Library.Dynamic.Client.base 0 (left ++ xs ++ right) ∗
        Library.Dynamic.Client.held γ (left ++ xs ++ right).length ⊢
    Logic.wp p (State.live (Instr.exec (d.invoke fn left.length xs.length) :: k) [] (d.ready (left ++ xs ++ right))) []
      post

Theseus.Library.Dynamic.Client.Context.read {d : Library.Dynamic.Client.Layout} {m : Memory} {p : Program} {n i : Nat}
  {x : Int} {b c : Block} (h : Library.Dynamic.Client.Context d n m) (ne : d.dataId ≠ d.answerId)
  (fits : i ≤ 2147483647) (cell : Logic.Indexed.Slot m { block := 2, index := i } b 0 Ty.int Phase.live (Value.num x)) :
  Logic.Eval p (d.read i) ((d.target m).install c) (Value.num x) ((d.target m).install c)

Theseus.Library.Dynamic.Client.Context.save {d : Library.Dynamic.Client.Layout} {m : Memory} {p : Program} {n i : Nat}
  {x : Int} {b : Block} (h : Library.Dynamic.Client.Context d n m) (ne : d.dataId ≠ d.answerId)
  (room : m.blocks.size < 2 ^ 31) (fits : i ≤ 2147483647)
  (cell : Logic.Indexed.Slot m { block := 2, index := i } b 0 Ty.int Phase.live (Value.num x)) :
  Logic.Exec p (d.save i) m (d.saved m x)

Theseus.Library.Dynamic.Client.save {d : Library.Dynamic.Client.Layout} {m : Memory} {p : Program} {xs : List Int}
  {γ : Iris.GName} {i : Nat} {x : Int} {k : Code} {post : Logic.Post} (h : Library.Dynamic.Client.Context d xs.length m)
  (ne : d.dataId ≠ d.answerId) (room : m.blocks.size < 2 ^ 31) (fits : xs.length ≤ 2147483647) (read : xs[i]? = some x)
  (next :
    Logic.Indexed.heap γ (d.saved m x) ∗
        Logic.Indexed.slice γ Library.Dynamic.Client.base 0 xs ∗
          Library.Dynamic.Client.held γ xs.length ∗ Library.Dynamic.Client.localInt γ m.blocks.size x ⊢
      Logic.wp p (State.live k [] (d.saved m x)) [] post) :
  Logic.Indexed.heap γ m ∗
      Logic.Indexed.slice γ Library.Dynamic.Client.base 0 xs ∗ Library.Dynamic.Client.held γ xs.length ⊢
    Logic.wp p (State.live (Instr.exec (d.save i) :: k) [] m) [] post

Theseus.Library.Dynamic.Client.Context.simple {d : Library.Dynamic.Client.Layout} {m : Memory} {n : Nat} {x : Int}
  (h : Library.Dynamic.Client.Context d n m) : Library.Dynamic.Simple (d.saved m x) 2

Theseus.Library.Dynamic.Client.Context.footprint {d : Library.Dynamic.Client.Layout} {m : Memory} {n : Nat} {x : Int}
  (h : Library.Dynamic.Client.Context d n m) :
  Library.Reverse.Client.Footprint (Library.Dynamic.released (d.saved m x) 2) [m.blocks.size, 1]

Theseus.Library.Dynamic.Client.finish {p : Program} {d : Library.Dynamic.Client.Layout} {m : Memory} {n : Nat}
  {γ : Iris.GName} {x : Int} (h : Library.Dynamic.Client.Context d n m) :
  Logic.Indexed.heap γ (Library.Dynamic.released (d.saved m x) 2) ∗
      Library.Dynamic.Client.localPtr γ ∗ Library.Dynamic.Client.localInt γ m.blocks.size x ⊢
    Logic.wp p
      (State.live (Library.Reverse.Client.code [Stmt.ret (some d.result)]) []
        (Library.Dynamic.released (d.saved m x) 2))
      [] (Library.Reverse.Client.result x)

Theseus.Library.Dynamic.Client.dispose {p : Program} {d : Library.Dynamic.Client.Layout} {m : Memory} {γ : Iris.GName}
  {x : Int} {xs : List Int} {k : Code} {post : Logic.Post} (h : Library.Dynamic.Client.Context d xs.length m)
  (ne : d.dataId ≠ d.answerId)
  (next :
    Logic.Indexed.heap γ (Library.Dynamic.released (d.saved m x) 2) ∗
        Library.Dynamic.Client.localPtr γ ∗ Library.Dynamic.Client.localInt γ m.blocks.size x ⊢
      Logic.wp p (State.live k [] (Library.Dynamic.released (d.saved m x) 2)) [] post) :
  Logic.Indexed.heap γ (d.saved m x) ∗
      Logic.Indexed.slice γ Library.Dynamic.Client.base 0 xs ∗
        Library.Dynamic.Client.held γ xs.length ∗ Library.Dynamic.Client.localInt γ m.blocks.size x ⊢
    Logic.wp p (State.live (Instr.exec d.dispose :: k) [] (d.saved m x)) [] post

Theseus.Library.Dynamic.Client.verify {p : Program} {d : Library.Dynamic.Client.Layout} {fn : String}
  {left xs right : List Int} {index : Nat} {answer : Int}
  (entry : Library.Dynamic.Client.Entry p d fn (left ++ xs ++ right) left.length xs.length index)
  (distinct : d.dataId ≠ d.answerId) (fits : ∀ (z : Int), z ∈ left ++ xs ++ right → Logic.Fits z)
  (bound : (left ++ xs ++ right).length ≤ 2147483647) (read : (left ++ xs.reverse ++ right)[index]? = some answer)
  (spec : Library.Reverse.Spec p fn) : Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Dynamic.reverse_spec {p : Program} (link : Header.Linked Library.Dynamic.library p) :
  Library.Reverse.Spec p Library.Dynamic.source.fn

Theseus.Library.Dynamic.verified : Logic.VerifiedMain Library.Dynamic.program (fun x => x = 30) fun x => False

Theseus.Library.Dynamic.safe (s : State)
  (path : Reaches Library.Dynamic.program Policy.all (initial Library.Dynamic.program) s) :
  match s, path with
  | State.live code values mem, path => ∃ t, Step Library.Dynamic.program Policy.all s t
  | State.final (Outcome.normal n), path => n = 30
  | State.final (Outcome.terminated reason), path => False
  | State.final (Outcome.fault f), path => False

Theseus.Library.Dynamic.only {o : Outcome} (path : OutcomeOf Library.Dynamic.program o) : o = Outcome.normal 30

Theseus.Library.Dynamic.event_witness :
  ∃ j,
    AllocationTrace.Projection Library.Dynamic.program Policy.all (initial Library.Dynamic.program)
      [AllocationTrace.Event.acquire { block := j, array := true, extent := 5 },
        AllocationTrace.Event.release { block := j, array := true, extent := 5 }, AllocationTrace.Event.boundary []]
      (State.final (Outcome.normal 30))

Theseus.Library.Dynamic.exact_result (o : Outcome) : OutcomeOf Library.Dynamic.program o ↔ o = Outcome.normal 30

Theseus.Library.Dynamic.wrong_result {z : Int} (ne : z ≠ 30) :
  ¬Logic.VerifiedMain Library.Dynamic.program (fun x => x = z) fun x => False
```

## Interrupted initialization and catch

```lean
Theseus.Library.Dynamic.Rollback.conditional {m : Memory} {p : Program} {z : Int} {test arg other : Expr}
  {cond thr : Info} (yes : Logic.Eval p test m (Value.num 1) m) (value : Logic.Eval p arg m (Value.num z) m)
  (ty : arg.info.ty = Ty.int) (rt : m.constantFloor = none) (room : m.blocks.size < 2 ^ 31) :
  Library.Dynamic.Rollback.Raises p (Expr.cond cond test (Expr.raise thr (some arg)) other) m z

Theseus.Library.Dynamic.Rollback.cleanup {m : Memory} {n : Nat} {xs : List Int} {z : Int} :
  (Library.Dynamic.install (Library.Dynamic.Rollback.before m n xs) (Library.Dynamic.Rollback.errorBlock z)).leave =
    Library.Dynamic.Rollback.restored m z

Theseus.Library.Dynamic.Rollback.reclaimed (m : Memory) (z : Int) :
  (Library.Dynamic.Rollback.restored m z).blocks[m.blocks.size]? = some none

Theseus.Library.Dynamic.Rollback.exception_live (m : Memory) (z : Int) :
  (Library.Dynamic.Rollback.restored m z).load (Library.Dynamic.Rollback.raised m).loc = Except.ok (Value.num z)

Theseus.Library.Dynamic.Rollback.unwind {m : Memory} {p : Program} {i ai del : Info} {e f : Expr} {es rest : List Expr}
  {n t : Nat} {xs : List Int} {z : Int} {k : Code} {vs : Stack} (type : i.ty = Ty.int.ptr)
  (bound : Logic.Eval p e m.enter (Value.num ↑n) m.enter) (elem : ai.ty = Ty.int.array t)
  (clauses : Library.Dynamic.Clauses p es xs) (space : (es ++ f :: rest).length ≤ n)
  (fail : Library.Dynamic.Rollback.Raises p f (Library.Dynamic.Rollback.before m n xs) z) (nz : m.blocks.size ≠ 0)
  (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32)
  (safe : escapesCleanup (Library.Dynamic.Rollback.raised m) k = false) :
  Logic.To p (State.live (Instr.exec (Library.Dynamic.Rollback.attempt del i ai e (es ++ f :: rest)) :: k) vs m)
    (State.live (Instr.propagate (Library.Dynamic.Rollback.raised m) :: k) vs (Library.Dynamic.Rollback.restored m z))

Theseus.Library.Dynamic.Rollback.preserve (m : Memory) (z : Int) (j : Nat) (lt : j < m.blocks.size) :
  (Library.Dynamic.Rollback.restored m z).blocks[j]? = m.blocks[j]?

Theseus.Library.Dynamic.Rollback.rule {m : Memory} {p : Program} {i ai del : Info} {e f : Expr} {es rest : List Expr}
  {n t : Nat} {xs : List Int} {z : Int} {k : Code} {vs : Stack} {γ : Iris.GName} (type : i.ty = Ty.int.ptr)
  (bound : Logic.Eval p e m.enter (Value.num ↑n) m.enter) (elem : ai.ty = Ty.int.array t)
  (clauses : Library.Dynamic.Clauses p es xs) (space : (es ++ f :: rest).length ≤ n)
  (fail : Library.Dynamic.Rollback.Raises p f (Library.Dynamic.Rollback.before m n xs) z) (nz : m.blocks.size ≠ 0)
  (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32)
  (safe : escapesCleanup (Library.Dynamic.Rollback.raised m) k = false) (rt : m.constantFloor = none) :
  Logic.Indexed.Rule γ p
    (State.live (Instr.exec (Library.Dynamic.Rollback.attempt del i ai e (es ++ f :: rest)) :: k) vs m) m iprop(emp) k
    vs (Library.Dynamic.Rollback.raisedPost m z)

Theseus.Library.Dynamic.Rollback.finish {p : Program} {id pos : String} {fallback : Expr} {z : Int} :
  Logic.To p
    (State.live
      (Instr.propagate (Library.Dynamic.Rollback.raised Library.Dynamic.Rollback.base) ::
        Library.Dynamic.Rollback.resumeCatch id pos fallback)
      [] (Library.Dynamic.Rollback.restored Library.Dynamic.Rollback.base z))
    (State.live [Instr.jump Jump.ret, Instr.endCall "main" Ty.int] [Value.num z] Library.Dynamic.Rollback.returned)

Theseus.Library.Dynamic.Rollback.empty (j : Nat) (b : Block) :
  Library.Dynamic.Rollback.returned.blocks[j]? ≠ some (some b)

Theseus.Library.Dynamic.Rollback.verify {p : Program} {id pos : String} {fallback : Expr} {z : Int} {stmt : Stmt}
  (entry : Library.Dynamic.Rollback.Entry p stmt id pos fallback)
  (body :
    ∀ (γ : Iris.GName),
      Logic.Indexed.Rule γ p
        (State.live (Instr.exec stmt :: Library.Dynamic.Rollback.resumeCatch id pos fallback) []
          Library.Dynamic.Rollback.base)
        Library.Dynamic.Rollback.base iprop(emp) (Library.Dynamic.Rollback.resumeCatch id pos fallback) []
        (Library.Dynamic.Rollback.raisedPost Library.Dynamic.Rollback.base z)) :
  Logic.VerifiedMain p (fun x => x = z) fun x => False

Theseus.Library.Dynamic.Rollback.entry :
  Library.Dynamic.Rollback.Entry Library.Dynamic.rollbackProgram Library.Dynamic.Rollback.body "d0"
    "examples/library/array_rollback.cpp:5:12" Library.Dynamic.Rollback.fallback

Theseus.Library.Dynamic.Rollback.throwing {p : Program} :
  Library.Dynamic.Rollback.Raises p Library.Dynamic.Rollback.failed
    (Library.Dynamic.Rollback.before Library.Dynamic.Rollback.base 4 [5]) 17

Theseus.Library.Dynamic.Rollback.verified :
  Logic.VerifiedMain Library.Dynamic.rollbackProgram (fun x => x = 17) fun x => False

Theseus.Library.Dynamic.Rollback.safe (s : State)
  (path : Reaches Library.Dynamic.rollbackProgram Policy.all (initial Library.Dynamic.rollbackProgram) s) :
  match s, path with
  | State.live code values mem, path => ∃ t, Step Library.Dynamic.rollbackProgram Policy.all s t
  | State.final (Outcome.normal n), path => n = 17
  | State.final (Outcome.terminated reason), path => False
  | State.final (Outcome.fault f), path => False

Theseus.Library.Dynamic.Rollback.only {o : Outcome} (path : OutcomeOf Library.Dynamic.rollbackProgram o) :
  o = Outcome.normal 17

Theseus.Library.Dynamic.Rollback.event_witness :
  ∃ j,
    AllocationTrace.Projection Library.Dynamic.rollbackProgram Policy.all (initial Library.Dynamic.rollbackProgram)
      [AllocationTrace.Event.acquire { block := j, array := true, extent := 4 },
        AllocationTrace.Event.release { block := j, array := true, extent := 4 }, AllocationTrace.Event.boundary []]
      (State.final (Outcome.normal 17))

Theseus.Library.Dynamic.Rollback.witness : OutcomeOf Library.Dynamic.rollbackProgram (Outcome.normal 17)

Theseus.Library.Dynamic.Rollback.exact_result (o : Outcome) :
  OutcomeOf Library.Dynamic.rollbackProgram o ↔ o = Outcome.normal 17

Theseus.Library.Dynamic.Rollback.wrong_result {z : Int} (ne : z ≠ 17) :
  ¬Logic.VerifiedMain Library.Dynamic.rollbackProgram (fun x => x = z) fun x => False
```

## Ownership transfers and move-only storage

```lean
Theseus.Logic.tickets.append {γ : Iris.GName} (xs ys : Logic.Batch) :
  Logic.tickets γ (xs ++ ys) ⊣⊢ Logic.tickets γ xs ∗ Logic.tickets γ ys

Theseus.Logic.Batch.exchange {γ : Iris.GName} {xs ys : Logic.Batch} {P Q : Logic.Facts}
  (unique : (List.map Prod.fst ys).Nodup) (valid : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ ys → Q k e)
  (transfer :
    ∀ (k : Logic.Key) (e : Logic.Entry), P k e → ¬k ∈ List.map Prod.fst xs → Q k e ∧ ¬k ∈ List.map Prod.fst ys) :
  Logic.inventory γ P ∗ Logic.tickets γ xs ⊢ |==> (Logic.inventory γ Q ∗ Logic.tickets γ ys)

Theseus.Logic.Indexed.Covers.append {xs ys : Logic.Batch} {m : Memory} {W V : Nat → Prop}
  (left : Logic.Indexed.Covers m xs W) (right : Logic.Indexed.Covers m ys V) :
  Logic.Indexed.Covers m (xs ++ ys) fun j => W j ∨ V j

Theseus.Logic.Indexed.Valid.single {m : Memory} {k : Logic.Key} {e : Logic.Entry} {j : Nat} {b : Block}
  (h : Logic.Indexed.Valid m k e) (atBlock : k.fst = j) (present : m.blocks[j]? = some (some b)) (one : b.size = 1) :
  k = Logic.ownerKey j ∨ k = Logic.cellKey { block := j }

Theseus.Logic.Indexed.Valid.record {m : Memory} {k : Logic.Key} {e : Logic.Entry} {j : Nat} {b : Block} {name : String}
  (h : Logic.Indexed.Valid m k e) (atBlock : k.fst = j) (present : m.blocks[j]? = some (some b))
  (record : b.ty = some (Ty.record name)) : k = Logic.ownerKey j

Theseus.Logic.Indexed.heap.exchange {γ : Iris.GName} {xs ys : Logic.Batch} {m out : Memory} {W : Nat → Prop}
  (consume : Logic.Indexed.Covers m xs W) (unique : (List.map Prod.fst ys).Nodup)
  (valid : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ ys → Logic.Indexed.Valid out k e)
  (source : ∀ (k : Logic.Key), k ∈ List.map Prod.fst ys → W k.fst ∨ m.blocks.size ≤ k.fst)
  (preserve : ∀ (j : Nat), j < m.blocks.size → ¬W j → out.blocks[j]? = m.blocks[j]?)
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Logic.tickets γ xs ⊢ |==> (Logic.Indexed.heap γ out ∗ Logic.tickets γ ys)

Theseus.Library.Method.pointer {m : Memory} {cls : String} {a : Addr} {p : Program} {i : Info} {id : String} {x : Addr}
  {j : Info} (ok : m.constantFloor = none) :
  have localMem := Library.Method.body cls a (Library.Method.Arg.pointer id x) m;
  Logic.Eval p (Expr.cast i "LValueToRValue" (Expr.var j id)) localMem (Value.ptr x) localMem

Theseus.Library.Method.record {m : Memory} {cls : String} {a d : Addr} {id name : String} :
  (Library.Method.body cls a (Library.Method.Arg.record id name d) m).lookup id = Except.ok (Value.loc d)

Theseus.Library.Method.enter_checked {m : Memory} {cls fn : String} {a : Addr} {arg : Library.Method.Arg} {p : Program}
  {k : Code} {i : Info} {vs : Stack} {code : Stmt} {result : Ty} {barrier : Bool} {order : List Nat} {args : Stack}
  (plain : isVirtual fn = false)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := { id := "this", ty := (Ty.record cls).ptr } :: arg.params, result := result,
          body := code, nonThrowing := barrier })
  (phase : dispatchPhase m (Value.loc a) k = Value.loc a) (ok : m.constantFloor = none)
  (room : m.blocks.size + arg.cost ≤ 2 ^ 31) (valid : Library.Method.Arg.valid m arg)
  (root : m.mostDerived (Value.ptr a) = Except.ok (Value.loc a)) (check : m.checkCall (Value.loc a) = Except.ok ())
  (className : m.recordName (Value.ptr a) = Except.ok cls) (hd : gather order args = (Value.ptr a :: arg.values, vs)) :
  Logic.To p (State.live (Instr.invoke i fn order :: k) args m)
    (State.live (Instr.exec code :: Instr.endCall fn result :: if barrier = true then Instr.barrier :: k else k) vs
      (Library.Method.frame cls a arg m))

Theseus.Library.Unique.Source.record_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.cls) p.records = some Library.Unique.Source.record

Theseus.Library.Unique.Source.empty_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.emptyName) p.funcs = some Library.Unique.Source.empty

Theseus.Library.Unique.Source.adopt_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.adoptName) p.funcs = some Library.Unique.Source.adopt

Theseus.Library.Unique.Source.move_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.moveName) p.funcs = some Library.Unique.Source.move

Theseus.Library.Unique.Source.assign_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.assignName) p.funcs = some Library.Unique.Source.assign

Theseus.Library.Unique.Source.get_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.getName) p.funcs = some Library.Unique.Source.get

Theseus.Library.Unique.Source.release_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.releaseName) p.funcs = some Library.Unique.Source.release

Theseus.Library.Unique.Source.reset_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.resetName) p.funcs = some Library.Unique.Source.reset

Theseus.Library.Unique.Source.destroy_def {p : Program} (link : Header.Linked Library.Unique.library p) :
  List.find? (fun x => x.name == Library.Unique.dtorName) p.funcs = some Library.Unique.Source.destroy

Theseus.Library.Unique.Target.transport {m out : Memory} {q : Library.Unique.Point} (h : Library.Unique.Target m q)
  (same : ∀ (j : Nat), q = some j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : Library.Unique.Target out q

Theseus.Library.Unique.Layout.bound {m : Memory} {s : Library.Unique.Site} (l : Library.Unique.Layout m s) :
  s.member < m.blocks.size

Theseus.Library.Unique.Layout.outside {m : Memory} {s : Library.Unique.Site} {j : Nat} (l : Library.Unique.Layout m s)
  (h : Library.Unique.Target m (some j)) : ¬s.ownsBlock j

Theseus.Library.Unique.Layout.address {m : Memory} {s : Library.Unique.Site} (l : Library.Unique.Layout m s) :
  m.address (Value.loc s.loc) = Except.ok (Value.ptr s.loc)

Theseus.Library.Unique.Layout.separate {m : Memory} {s : Library.Unique.Site} {j : Nat} {d : Library.Unique.Site}
  (a : Library.Unique.Layout m s) (b : Library.Unique.Layout m d) (ne : s.root ≠ d.root) (hs : s.ownsBlock j)
  (hd : d.ownsBlock j) : False

Theseus.Library.Unique.Ready.of_layout {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (l : Library.Unique.Layout m s) (h : Library.Unique.Target m q)
  (slot : ∃ b, Logic.Indexed.Slot m s.field b 0 Ty.int.ptr Phase.live (Library.Unique.ptr q)) :
  Library.Unique.Ready m s q

Theseus.Library.Unique.Ready.runtime {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) : m.constantFloor = none

Theseus.Library.Unique.Ready.transport {m out : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (rt : out.constantFloor = none)
  (same : ∀ (j : Nat), j < m.blocks.size → s.ownsBlock j ∨ q = some j → out.blocks[j]? = m.blocks[j]?) :
  Library.Unique.Ready out s q

Theseus.Library.Unique.Ready.write {m : Memory} {s : Library.Unique.Site} {q r : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (adopt : Library.Unique.Target m r) :
  Library.Unique.Ready (Logic.Indexed.put m s.field (s.image q) (Library.Unique.ptr r)) s r

Theseus.Library.Unique.Ready.inside {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {arg : Library.Method.Arg} (h : Library.Unique.Ready m s q) (name : arg.distinct) :
  Library.Unique.Inside (Library.Unique.localMem s arg m) s q

Theseus.Library.Unique.Inside.read {p : Program} {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {phase : Phase} (h : Library.Unique.Inside m s q phase) (pos : String) :
  Logic.Eval p (Library.Unique.Source.read pos) m (Library.Unique.ptr q) m

Theseus.Library.Unique.Inside.write {p : Program} {m : Memory} {s : Library.Unique.Site} {q r : Library.Unique.Point}
  {e : Expr} (h : Library.Unique.Inside m s q) (pos : String) (rhs : Logic.Eval p e m (Library.Unique.ptr r) m) :
  Logic.Exec p (Library.Unique.Source.write pos e) m (Logic.Indexed.put m s.field (s.image q) (Library.Unique.ptr r))

Theseus.Library.Unique.get {p : Program} {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Unique.library p)
  (h : Library.Unique.Ready m s q) (hd : gather order stack = ([Value.ptr s.loc], vs))
  (phase : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.getName order :: k) stack m)
    (State.live k (Library.Unique.ptr q :: vs) (Library.Method.padded m 1))

Theseus.Library.Unique.get_post (m : Memory) : Library.Unique.Post m (Library.Method.padded m 1) 1 (fun x => False) none

Theseus.Library.Unique.release_post {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) :
  Library.Unique.Post m (Library.Unique.releaseMem m s q) 2 (fun x => x = s.member) none

Theseus.Library.Unique.asset.exclusive {γ : Iris.GName} {j : Nat} {x y : Int} :
  Library.Unique.asset γ (some (j, x)) ∗ Library.Unique.asset γ (some (j, y)) ⊢ False

Theseus.Library.Unique.asset.apart {γ : Iris.GName} {q r : Library.Unique.Holding} :
  Library.Unique.asset γ q ∗ Library.Unique.asset γ r ⊢ ⌜Library.Unique.Apart q r⌝

Theseus.Library.Unique.asset.borrow {γ : Iris.GName} {j : Nat} {x : Int} :
  Library.Unique.asset γ (some (j, x)) ⊢
    Logic.Indexed.integer γ { block := j } 0 x ∗
      ∀ y, Logic.Indexed.integer γ { block := j } 0 y -∗ Library.Unique.asset γ (some (j, y))

Theseus.Library.Unique.asset.fresh {γ : Iris.GName} {x : Int} {m out : Memory}
  (h : Library.Dynamic.Allocated m out false 1 (some [x])) :
  Logic.Indexed.heap γ m ⊢ |==> (Logic.Indexed.heap γ out ∗ Library.Unique.asset γ (some (m.blocks.size, x)))

Theseus.Library.Unique.asset.dispose {γ : Iris.GName} {j : Nat} {x : Int} {m : Memory} {e : Expr} {i : Info}
  {p : Program} (ptrEval : Logic.Eval p e m (Value.ptr { block := j }) m) (plain : Library.Dynamic.Simple m j) :
  Logic.Indexed.Expression γ p (Expr.deleteObj i false e) m (Library.Unique.asset γ (some (j, x)))
    (Library.Dynamic.freed m j)

Theseus.Library.Unique.asset.stale {γ : Iris.GName} {j : Nat} {x : Int} {m : Memory} (gone : m.blocks[j]? = some none) :
  Logic.Indexed.heap γ m ∗ Library.Unique.asset γ (some (j, x)) ⊢ False

Theseus.Library.Unique.payload.asset {γ : Iris.GName} {h : Library.Unique.Holding} :
  Logic.tickets γ (Library.Unique.payload h) ⊣⊢ Library.Unique.asset γ h

Theseus.Library.Unique.payload.covers {m : Memory} {h : Library.Unique.Holding}
  (ready : Library.Unique.Target m (Library.Unique.targetOf h)) :
  Logic.Indexed.Covers m (Library.Unique.payload h) fun j => Library.Unique.targetOf h = some j

Theseus.Library.Unique.record.unique {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (l : Library.Unique.Layout m s) : (List.map Prod.fst (Library.Unique.record s q)).Nodup

Theseus.Library.Unique.record.inside {s : Library.Unique.Site} {q : Library.Unique.Point} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Unique.record s q)) : s.ownsBlock k.fst

Theseus.Library.Unique.record.covers {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (l : Library.Unique.Layout m s) : Logic.Indexed.Covers m (Library.Unique.record s q) s.ownsBlock

Theseus.Library.Unique.record.valid {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point} {k : Logic.Key}
  {e : Logic.Entry} (ready : Library.Unique.Ready m s q) (mem : (k, e) ∈ Library.Unique.record s q) :
  Logic.Indexed.Valid m k e

Theseus.Library.Unique.handle.exclusive {s d : Library.Unique.Site} {γ : Iris.GName} {q r : Library.Unique.Point} :
  Library.Unique.handle γ s q ∗ Library.Unique.handle γ d r ⊢ ⌜s.root ≠ d.root⌝

Theseus.Library.Unique.handle.ready {m : Memory} {s : Library.Unique.Site} {γ : Iris.GName} {q : Library.Unique.Point}
  (l : Library.Unique.Layout m s) (target : Library.Unique.Target m q) :
  Logic.Indexed.heap γ m ∗ Library.Unique.handle γ s q ⊢ ⌜Library.Unique.Ready m s q⌝

Theseus.Library.Unique.Post.runtime {m out : Memory} {q : Library.Unique.Point} {n : Nat} {writes : Nat → Prop}
  (post : Library.Unique.Post m out n writes q) (rt : m.constantFloor = none) : out.constantFloor = none

Theseus.Library.Unique.handle.transfer {m out : Memory} {s : Library.Unique.Site} {γ : Iris.GName}
  {q r : Library.Unique.Point} {h : Library.Unique.Holding} {n : Nat} {writes : Nat → Prop}
  (l : Library.Unique.Layout m s) (target : Library.Unique.Target m (Library.Unique.targetOf h))
  (ready : Library.Unique.Ready out s r) (post : Library.Unique.Post m out n writes (Library.Unique.targetOf h))
  (inside : ∀ (j : Nat), writes j → s.ownsBlock j) :
  Logic.Indexed.heap γ m ∗ Library.Unique.handle γ s q ∗ Library.Unique.asset γ h ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Unique.handle γ s r)

Theseus.Library.Unique.handle.move {m out : Memory} {s d : Library.Unique.Site} {γ : Iris.GName}
  {q r u v : Library.Unique.Point} {h : Library.Unique.Holding} {n : Nat} {writes : Nat → Prop}
  (old : Library.Unique.Layout m s) (src : Library.Unique.Layout m d)
  (target : Library.Unique.Target m (Library.Unique.targetOf h)) (dest : Library.Unique.Ready out s u)
  (after : Library.Unique.Ready out d v) (post : Library.Unique.Post m out n writes (Library.Unique.targetOf h))
  (ne : s.root ≠ d.root) (inside : ∀ (j : Nat), writes j → s.ownsBlock j ∨ d.ownsBlock j) :
  Logic.Indexed.heap γ m ∗ Library.Unique.handle γ s q ∗ Library.Unique.handle γ d r ∗ Library.Unique.asset γ h ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Unique.handle γ s u ∗ Library.Unique.handle γ d v)
```

## List and upstream source identity

```lean
Theseus.Library.IntList.linked : Header.Linked Library.IntList.library Library.IntList.program

Theseus.Library.IntList.classes :
  List.map (fun x => x.name) Library.IntList.library.records = [Library.IntList.nodeCls, Library.IntList.cls]

Theseus.Library.IntList.methods :
  List.map (fun x => x.name) Library.IntList.library.funcs =
    [Library.IntList.nodeCtorName, Library.IntList.ctorName, Library.IntList.emptyName, Library.IntList.pushName,
      Library.IntList.popName, Library.IntList.reverseName, Library.IntList.clearName, Library.IntList.dtorName]

Theseus.Library.IntList.history :
  ∃ a b c,
    a ≠ b ∧
      a ≠ c ∧
        b ≠ c ∧
          AllocationTrace.Projection Library.IntList.program Policy.all (initial Library.IntList.program)
            [AllocationTrace.Event.acquire { block := a, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := b, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := c, array := false, extent := 1 },
              AllocationTrace.Event.release { block := a, array := false, extent := 1 },
              AllocationTrace.Event.release { block := b, array := false, extent := 1 },
              AllocationTrace.Event.release { block := c, array := false, extent := 1 },
              AllocationTrace.Event.boundary []]
            (State.final (Outcome.normal 42))

Theseus.Library.IntList.witness : OutcomeOf Library.IntList.program (Outcome.normal 42)

Theseus.Library.Ring.linkWindow : Header.Linked Library.Ring.library Library.Ring.window

Theseus.Library.Ring.linkWeighted : Header.Linked Library.Ring.library Library.Ring.weighted

Theseus.Library.Ring.ring_layout :
  Library.Ring.shape Library.Ring.library.records Library.Ring.ringName =
    some (32, 8, [(0, 8), (8, 8), (16, 8), (24, 8), (0, 0)])

Theseus.Library.Ring.iterator_layout :
  Library.Ring.shape Library.Ring.library.records Library.Ring.iteratorName = some (16, 8, [(0, 8), (8, 8)])

Theseus.Library.Ring.popper_layout :
  Library.Ring.shape Library.Ring.library.records Library.Ring.popperName = some (1, 1, [])

Theseus.Library.Ring.popper_identity : Library.Ring.reserved Library.Ring.library.records = some (2, 6, some (0, 0))
```

## Batch agreement, pointer comparison and effectful arguments

```lean
Theseus.Logic.tickets.extract {xs : Logic.Batch} {γ : Iris.GName} {k : Logic.Key} {e : Logic.Entry}
  (mem : (k, e) ∈ xs) : Logic.tickets γ xs ⊢ Logic.ticket γ k e

Theseus.Logic.tickets.valid {xs : Logic.Batch} {γ : Iris.GName} {P : Logic.Facts} :
  Logic.inventory γ P ∗ Logic.tickets γ xs ⊢ ⌜∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ xs → P k e⌝

Theseus.Logic.tickets.excludes {xs : Logic.Batch} {γ : Iris.GName} {k : Logic.Key} {e : Logic.Entry} :
  Logic.ticket γ k e ∗ Logic.tickets γ xs ⊢ ⌜¬k ∈ List.map Prod.fst xs⌝

Theseus.Logic.tickets.nodup {xs : Logic.Batch} {γ : Iris.GName} : Logic.tickets γ xs ⊢ ⌜(List.map Prod.fst xs).Nodup⌝

Theseus.Logic.tickets.disjoint {xs ys : Logic.Batch} {γ : Iris.GName} :
  Logic.tickets γ xs ∗ Logic.tickets γ ys ⊢ ⌜∀ (k : Logic.Key), k ∈ List.map Prod.fst xs → ¬k ∈ List.map Prod.fst ys⌝

Theseus.Logic.Eval.pointer_compare {p : Program} {m : Memory} {l r : Expr} {i : Info} {op : String} {a b : Addr}
  {z : Value}
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary i op l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary i op false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary i op true :: k) vs m])
  (left : Logic.Eval p l m (Value.ptr a) m) (right : Logic.Eval p r m (Value.ptr b) m)
  (ab : m.unspecifiedEq a b = false) (ba : m.unspecifiedEq b a = false)
  (compute : binaryOp m i.ty op (Value.ptr a) (Value.ptr b) = Except.ok (m, z)) :
  Logic.Eval p (Expr.binary i op l r) m z m

Theseus.Logic.relative_null {m : Memory} {a : Addr} (guarded : m.blocks[0]? = some none) (nz : a.block ≠ 0) :
  m.relative a Addr.null = none

Theseus.Logic.compare_null {m : Memory} {j : Nat} (guarded : m.blocks[0]? = some none) :
  binaryOp m Ty.bool "==" (Value.ptr { block := j }) (Value.ptr Addr.null) = Except.ok (m, boolean (j == 0)) ∧
    binaryOp m Ty.bool "!=" (Value.ptr { block := j }) (Value.ptr Addr.null) = Except.ok (m, boolean (j != 0))

Theseus.Logic.null_specified {m : Memory} (a : Addr) (guarded : m.blocks[0]? = some none) :
  m.unspecifiedEq a Addr.null = false ∧ m.unspecifiedEq Addr.null a = false

Theseus.Logic.Eval.null_eq {p : Program} {m : Memory} {l r : Expr} {i : Info} {j : Nat}
  (guarded : m.blocks[0]? = some none) (ty : i.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary i "==" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary i "==" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary i "==" true :: k) vs m])
  (left : Logic.Eval p l m (Value.ptr { block := j }) m) (right : Logic.Eval p r m (Value.ptr Addr.null) m) :
  Logic.Eval p (Expr.binary i "==" l r) m (boolean (j == 0)) m

Theseus.Logic.Eval.null_ne {p : Program} {m : Memory} {l r : Expr} {i : Info} {j : Nat}
  (guarded : m.blocks[0]? = some none) (ty : i.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary i "!=" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary i "!=" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary i "!=" true :: k) vs m])
  (left : Logic.Eval p l m (Value.ptr { block := j }) m) (right : Logic.Eval p r m (Value.ptr Addr.null) m) :
  Logic.Eval p (Expr.binary i "!=" l r) m (boolean (j != 0)) m

Theseus.Logic.Arguments.call2_after {p : Program} {m out : Memory} {i : Info} {f : String} {a b : Expr} {x y : Value}
  {k : Code} {vs : Stack} {C : State → Prop} (compose : ∀ (s t : State), Logic.To p s t → C t → C s)
  (split :
    (∀ (u : State), Step p Policy.all (State.live (Instr.eval (Expr.call i f [a, b]) :: k) vs m) u → C u) →
      C (State.live (Instr.eval (Expr.call i f [a, b]) :: k) vs m))
  (left : Logic.Eval p a m x m) (right : Logic.Eval p b m y out) (later : Logic.Eval p a out x out)
  (post :
    ∀ (order : List Nat) (args : Stack),
      gather order args = ([x, y], vs) → C (State.live (Instr.invoke i f order :: k) args out)) :
  C (State.live (Instr.eval (Expr.call i f [a, b]) :: k) vs m)

Theseus.Logic.Indexed.Invocation.nullary {γ : Iris.GName} {p : Program} {name : String} {a : Addr} {m : Memory}
  {P : Logic.Assertion} {k : Code} {vs : Stack} {Q : Logic.Ensures} {i : Info} {self : Expr}
  (invoke : Logic.Indexed.Invocation γ p name [Value.ptr a] m P k vs Q)
  (receiver : Logic.Eval p self m (Value.ptr a) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i name [self]) :: k) vs m) m P k vs Q

Theseus.Logic.Indexed.Invocation.unary {γ : Iris.GName} {p : Program} {name : String} {a : Addr} {m : Memory}
  {P : Logic.Assertion} {k : Code} {vs : Stack} {Q : Logic.Ensures} {i : Info} {self arg : Expr} {v : Value}
  (invoke : Logic.Indexed.Invocation γ p name [Value.ptr a, v] m P k vs Q)
  (receiver : Logic.Eval p self m (Value.ptr a) m) (other : Logic.Eval p arg m v m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i name [self, arg]) :: k) vs m) m P k vs Q

Theseus.Logic.Indexed.Invocation.unary_change {γ : Iris.GName} {p : Program} {name : String} {a : Addr} {m out : Memory}
  {P R : Logic.Assertion} {k : Code} {vs : Stack} {Q : Logic.Ensures} {i : Info} {self arg : Expr} {v : Value}
  (invoke : Logic.Indexed.Invocation γ p name [Value.ptr a, v] out P k vs Q)
  (first : Logic.Eval p self m (Value.ptr a) m) (last : Logic.Eval p self out (Value.ptr a) out)
  (other : Logic.Eval p arg m v out) (transfer : Logic.Indexed.heap γ m ∗ R ⊢ |==> (Logic.Indexed.heap γ out ∗ P)) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i name [self, arg]) :: k) vs m) m R k vs Q

Theseus.Library.Root.specified {m : Memory} {x y : Nat} {t : Ty} (a : Library.Root m x t) (b : Library.Root m y t) :
  m.unspecifiedEq { block := x } { block := y } = false

Theseus.Library.Root.compare {m : Memory} {x y : Nat} {t : Ty} (a : Library.Root m x t) (b : Library.Root m y t) :
  binaryOp m Ty.bool "!=" (Value.ptr { block := x }) (Value.ptr { block := y }) = Except.ok (m, boolean (x != y))

Theseus.Library.Root.eval_ne {p : Program} {m : Memory} {x y : Nat} {t : Ty} {l r : Expr} {i : Info}
  (a : Library.Root m x t) (b : Library.Root m y t) (ty : i.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary i "!=" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary i "!=" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary i "!=" true :: k) vs m])
  (left : Logic.Eval p l m (Value.ptr { block := x }) m) (right : Logic.Eval p r m (Value.ptr { block := y }) m) :
  Logic.Eval p (Expr.binary i "!=" l r) m (boolean (x != y)) m

Theseus.Library.PointerLocal.reserve {m : Memory} {id : String} {t : Ty} (room : m.blocks.size < 2 ^ 31) :
  m.enter.reserveLocal { id := id, ty := t.ptr } =
    Except.ok (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t), Library.PointerLocal.addr m)

Theseus.Library.PointerLocal.init {m : Memory} {id : String} {t : Ty} {a : Addr} (nz : m.blocks.size ≠ 0) :
  (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t)).initScalar (Library.PointerLocal.addr m)
      (Value.ptr a) =
    Except.ok (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a))

Theseus.Library.PointerLocal.declare {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i : Info} {e : Expr}
  {cast : String} (room : m.blocks.size < 2 ^ 31) (nz : m.blocks.size ≠ 0)
  (read :
    Logic.Eval p (Expr.cast i cast e) (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t))
      (Value.ptr a) (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t))) :
  Logic.Exec p (Stmt.seq [Stmt.decl { id := id, ty := t.ptr } (Expr.cast i cast e)]) m.enter
    (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a))

Theseus.Library.PointerLocal.prior {m : Memory} (id : String) (b : Block) {n : Nat} (lt : n < m.blocks.size) :
  (Library.PointerLocal.place m id b).blocks[n]? = m.blocks[n]?

Theseus.Library.PointerLocal.slot {m : Memory} {d : Addr} {b : Block} {g : Nat} {u : Ty} {w : Value} (id : String)
  (block : Block) (h : Logic.Indexed.Slot m d b g u Phase.live w) :
  Logic.Indexed.Slot (Library.PointerLocal.place m id block) d b g u Phase.live w

Theseus.Library.PointerLocal.runtime {m : Memory} (id : String) (b : Block) (rt : m.constantFloor = none) :
  (Library.PointerLocal.place m id b).constantFloor = none

Theseus.Library.PointerLocal.commute {m : Memory} {d : Addr} {b : Block} {g : Nat} {u : Ty} {w : Value} (id : String)
  (block : Block) (v : Value) (h : Logic.Indexed.Slot m d b g u Phase.live w) :
  Logic.Indexed.put (Library.PointerLocal.place m id block) d b v =
    Library.PointerLocal.place (Logic.Indexed.put m d b v) id block

Theseus.Library.PointerLocal.read {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i j : Info}
  (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
  have mem := Library.PointerLocal.place m id (Library.PointerLocal.filled id t a);
  Logic.Eval p (Expr.cast i "LValueToRValue" (Expr.var j id)) mem (Value.ptr a) mem

Theseus.Library.PointerLocal.leave {m : Memory} {id : String} {t : Ty} {a : Addr} :
  (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)).leave = Library.Method.padded m 1
```

## Observation, release, replacement and moves

```lean
Theseus.Library.Unique.Target.bound {m : Memory} {j : Nat} (h : Library.Unique.Target m (some j)) : j < m.blocks.size

Theseus.Library.Unique.Target.fresh {m out : Memory} {x : Int}
  (h : Library.Dynamic.Allocated m out false 1 (some [x])) : Library.Unique.Target out (some m.blocks.size)

Theseus.Library.Unique.Target.disposed {m : Memory} {q : Library.Unique.Point} {j : Nat} (h : Library.Unique.Target m q)
  (eq : q = some j) : (Library.Unique.dispose m q).blocks[j]? = some none

Theseus.Library.Unique.Target.delete {p : Program} {m : Memory} {q : Library.Unique.Point} {e : Expr} {i : Info}
  (h : Library.Unique.Target m q) (read : Logic.Eval p e m (Library.Unique.ptr q) m) :
  Logic.Eval p (Expr.deleteObj i false e) m Value.unit (Library.Unique.dispose m q)

Theseus.Library.Unique.Target.inside {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {arg : Library.Method.Arg} (h : Library.Unique.Target m q) : Library.Unique.Target (Library.Unique.localMem s arg m) q

Theseus.Library.Unique.Target.dispose_local {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {arg : Library.Method.Arg} (h : Library.Unique.Target m q) :
  Library.Unique.dispose (Library.Unique.localMem s arg m) q =
    Library.Unique.localMem s arg (Library.Unique.dispose m q)

Theseus.Library.Unique.Layout.preserve {m out : Memory} {s : Library.Unique.Site} (l : Library.Unique.Layout m s)
  (other : ∀ (j : Nat), s.ownsBlock j → out.blocks[j]? = m.blocks[j]?) : Library.Unique.Layout out s

Theseus.Library.Unique.Ready.not_owned {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (j : Nat) (own : s.ownsBlock j) : q ≠ some j

Theseus.Library.Unique.Ready.disposed_layout {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) : Library.Unique.Layout (Library.Unique.dispose m q) s

Theseus.Library.Unique.Ready.disposed_cell {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) :
  Logic.Indexed.Slot (Library.Unique.dispose m q) s.field (s.image q) 0 Ty.int.ptr Phase.live (Library.Unique.ptr q)

Theseus.Library.Unique.Ready.padded {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (n : Nat) : Library.Unique.Ready (Library.Method.padded m n) s q

Theseus.Library.Unique.release_ready {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) : Library.Unique.Ready (Library.Unique.releaseMem m s q) s none

Theseus.Library.Unique.get_ready {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) : Library.Unique.Ready (Library.Method.padded m 1) s q

Theseus.Library.Unique.reset_ready {m : Memory} {s : Library.Unique.Site} {q r : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (new : Library.Unique.Target m r) (ne : ∀ (j : Nat), q = some j → r ≠ some j) :
  Library.Unique.Ready (Library.Unique.resetMem m s q r) s r

Theseus.Library.Unique.after_dispose {m out : Memory} {q : Library.Unique.Point} {W : Nat → Prop} {n : Nat}
  (h : Library.Unique.Target m q) (ne : ∀ (j : Nat), W j → q ≠ some j)
  (effect : Logic.Indexed.Changes (Library.Unique.dispose m q) out n W) : Library.Unique.Post m out n W q

Theseus.Library.Unique.reset_post {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (r : Library.Unique.Point) :
  Library.Unique.Post m (Library.Unique.resetMem m s q r) 2 (fun x => x = s.member) q

Theseus.Library.Unique.release {p : Program} {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Unique.library p)
  (h : Library.Unique.Ready m s q) (hd : gather order stack = ([Value.ptr s.loc], vs))
  (phase : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.releaseName order :: k) stack m)
    (State.live k (Library.Unique.ptr q :: vs) (Library.Unique.releaseMem m s q))

Theseus.Library.Unique.reset {p : Program} {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Unique.library p)
  (h : Library.Unique.Ready m s q) (r : Library.Unique.Point)
  (hd : gather order stack = ([Value.ptr s.loc, Library.Unique.ptr r], vs))
  (phase : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.resetName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.Unique.resetMem m s q r))

Theseus.Library.Unique.Layout.root {m : Memory} {s : Library.Unique.Site} (l : Library.Unique.Layout m s) :
  Library.Root m s.root Library.Unique.ty

Theseus.Library.Unique.Ready.local_ready {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  {a : Library.Unique.Site} {arg : Library.Method.Arg} (h : Library.Unique.Ready m s q) :
  Library.Unique.Ready (Library.Unique.localMem a arg m) s q

Theseus.Library.Unique.Ready.enter {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) : Library.Unique.Ready m.enter s q

Theseus.Library.Unique.different {m : Memory} {s d : Library.Unique.Site} {p : Program} {q r : Library.Unique.Point}
  (dst : Library.Unique.Ready m s q) (src : Library.Unique.Ready m d r) :
  Logic.Eval p Library.Unique.Source.different (Library.Unique.localMem s (Library.Unique.moved d) m)
    (boolean (s.root != d.root)) (Library.Unique.localMem s (Library.Unique.moved d) m)

Theseus.Library.Unique.method_one {m : Memory} {p : Program} {i : Info} {k : Code} {vs : Stack} {fn : String}
  {self arg : Expr} (method : isMethod p fn = true) :
  Logic.To p (State.live (Instr.eval (Expr.call i fn [self, arg]) :: k) vs m)
    (State.live (Instr.eval self :: Instr.eval arg :: Instr.invoke i fn [0, 1] :: k) vs m)

Theseus.Library.Unique.assign_start {m : Memory} {s d : Library.Unique.Site} {p : Program} {q r : Library.Unique.Point}
  {i : Info} {k : Code} {vs : Stack} {order : List Nat} {stack : Stack} (link : Header.Linked Library.Unique.library p)
  (dst : Library.Unique.Ready m s q) (src : Library.Unique.Ready m d r)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc d.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.assignName order :: k) stack m)
    (State.live
      (Instr.eval Library.Unique.Source.different ::
        Instr.choose Library.Unique.Source.different.info
            [Instr.exec (Stmt.block [Stmt.eval Library.Unique.Source.transfer])] [Instr.exec Stmt.skip] ::
          Instr.exec (Stmt.ret (some Library.Unique.Source.result)) ::
            Library.Unique.exitCode Library.Unique.assignName Library.Unique.ty k)
      vs (Library.Unique.localMem s (Library.Unique.moved d) m))

Theseus.Library.Unique.self_result {m : Memory} {s d : Library.Unique.Site} {p : Program} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) :
  Logic.Eval p Library.Unique.Source.result (Library.Unique.localMem s (Library.Unique.moved d) m) (Value.loc s.loc)
    (Library.Unique.localMem s (Library.Unique.moved d) m)

Theseus.Library.Unique.assign_self {m : Memory} {s : Library.Unique.Site} {p : Program} {q : Library.Unique.Point}
  {i : Info} {k : Code} {vs : Stack} {order : List Nat} {stack : Stack} (link : Header.Linked Library.Unique.library p)
  (dst : Library.Unique.Ready m s q) (hd : gather order stack = ([Value.ptr s.loc, Value.loc s.loc], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.assignName order :: k) stack m)
    (State.live k (Value.loc s.loc :: vs) (Library.Method.padded m 1))

Theseus.Library.Unique.Target.update {m : Memory} {d : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Target m q) (l : Library.Unique.Layout m d) (r v : Library.Unique.Point) :
  Library.Unique.Target (Library.Unique.set m d r v) q

Theseus.Library.Unique.Ready.frame {m : Memory} {s d : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) (l : Library.Unique.Layout m d) (ne : s.root ≠ d.root) (r v : Library.Unique.Point) :
  Library.Unique.Ready (Library.Unique.set m d r v) s q

Theseus.Library.Unique.Ready.frame_dispose {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s none) (old : Library.Unique.Target m q) :
  Library.Unique.Ready (Library.Unique.dispose m q) s none

Theseus.Library.Unique.assign_ready {m : Memory} {s d : Library.Unique.Site} {q r : Library.Unique.Point}
  (dst : Library.Unique.Ready m s q) (src : Library.Unique.Ready m d r) (ne : s.root ≠ d.root)
  (apart : ∀ (j : Nat), q = some j → r ≠ some j) :
  Library.Unique.Ready (Library.Unique.assignMem m s d q r) s r ∧
    Library.Unique.Ready (Library.Unique.assignMem m s d q r) d none

Theseus.Library.Unique.assign_post {m : Memory} {s d : Library.Unique.Site} {q r : Library.Unique.Point}
  (dst : Library.Unique.Ready m s q) (src : Library.Unique.Ready m d r) (ne : s.root ≠ d.root) :
  Library.Unique.Post m (Library.Unique.assignMem m s d q r) 5 (fun j => j = s.member ∨ j = d.member) q

Theseus.Library.Unique.release_at {m : Memory} {d : Library.Unique.Site} {p : Program} {r : Library.Unique.Point}
  {k : Code} {vs : Stack} {pos id : String} (link : Header.Linked Library.Unique.library p)
  (h : Library.Unique.Ready m d r) (lookup : m.lookup id = Except.ok (Value.loc d.loc))
  (phase : dispatchPhase m (Value.loc d.loc) k = Value.loc d.loc) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.eval (Library.Unique.Source.releaseAt pos id) :: k) vs m)
    (State.live k (Library.Unique.ptr r :: vs) (Library.Unique.releaseMem m d r))

Theseus.Library.Unique.transfer {m : Memory} {s d : Library.Unique.Site} {p : Program} {q r : Library.Unique.Point}
  {k : Code} {vs : Stack} (link : Header.Linked Library.Unique.library p) (dst : Library.Unique.Ready m s q)
  (src : Library.Unique.Ready m d r) (ne : s.root ≠ d.root) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 5 ≤ 2 ^ 31) :
  Logic.To p
    (State.live (Instr.exec (Stmt.eval Library.Unique.Source.transfer) :: k) vs (Library.Unique.branchMem s d m))
    (State.live k vs (Library.Method.padded (Library.Unique.branchMem s d (Library.Unique.movedMem m s d q r)) 4))

Theseus.Library.Unique.assign {m : Memory} {s d : Library.Unique.Site} {p : Program} {q r : Library.Unique.Point}
  {k : Code} {vs : Stack} {i : Info} {order : List Nat} {stack : Stack} (link : Header.Linked Library.Unique.library p)
  (dst : Library.Unique.Ready m s q) (src : Library.Unique.Ready m d r) (ne : s.root ≠ d.root)
  (apart : ∀ (j : Nat), q = some j → r ≠ some j) (hd : gather order stack = ([Value.ptr s.loc, Value.loc d.loc], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 5 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Unique.assignName order :: k) stack m)
    (State.live k (Value.loc s.loc :: vs) (Library.Unique.assignMem m s d q r))
```

## Move-only contracts and linked witnesses

```lean
Theseus.Library.Unique.View.borrow (V : Library.Unique.View) (γ : Iris.GName) (s : Library.Unique.Site) (j : Nat)
  (x : Int) :
  V.own γ s (some (j, x)) ⊢
    V.hold γ s (some j) ∗
      Logic.Indexed.integer γ { block := j } 0 x ∗
        ∀ y, V.hold γ s (some j) -∗ Logic.Indexed.integer γ { block := j } 0 y -∗ V.own γ s (some (j, y))

Theseus.Library.Unique.View.in_bounds {m : Memory} {s : Library.Unique.Site} (V : Library.Unique.View) (l : V.live m s)
  {j : Nat} (owns : s.ownsBlock j) : j < m.blocks.size

Theseus.Library.Unique.View.after_new {m out : Memory} {s : Library.Unique.Site} {h : Library.Unique.Holding} {x : Int}
  (V : Library.Unique.View) (ok : V.valid m s h) (a : Library.Dynamic.Allocated m out false 1 (some [x])) :
  V.valid out s h

Theseus.Library.Unique.View.receiver {p : Program} {m : Memory} {s : Library.Unique.Site} {u : Info} {pos : String}
  (V : Library.Unique.View) (ok : V.live m s) (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) :
  Logic.Eval p (Library.Unique.receiver pos u s.id) m (Value.ptr s.loc) m

Theseus.Library.Unique.Reset.fresh {p : Program} {V : Library.Unique.View} {m : Memory} {γ : Iris.GName}
  {s : Library.Unique.Site} {h : Library.Unique.Holding} {x : Int} {k : Code} {vs : Stack} {i o u : Info} {e : Expr}
  {pos : String} (call : Library.Unique.Reset p V) (ordinary : Logic.Object.Ordinary k) (valid : V.valid m s h)
  (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (runtime : m.constantFloor = none) (type : o.ty = Ty.int.ptr)
  (arg : Logic.Eval p e m (Value.num x) m) (room : m.blocks.size + 3 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live
      (Instr.eval
          (Expr.call i Library.Unique.resetName [Library.Unique.receiver pos u s.id, Expr.newObj o none (some e)]) ::
        k)
      vs m)
    m (V.own γ s h) k vs
    (Library.Unique.replaced V γ (Library.Dynamic.install m (Library.Dynamic.scalar x)) s h (some (m.blocks.size, x)))

Theseus.Library.Unique.Reset.clear {p : Program} {V : Library.Unique.View} {m : Memory} {γ : Iris.GName}
  {s : Library.Unique.Site} {h : Library.Unique.Holding} {k : Code} {vs : Stack} {i u : Info} {e : Expr} {pos : String}
  (call : Library.Unique.Reset p V) (ordinary : Logic.Object.Ordinary k) (valid : V.valid m s h)
  (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (null : Logic.Eval p e m (Value.ptr Addr.null) m)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live (Instr.eval (Expr.call i Library.Unique.resetName [Library.Unique.receiver pos u s.id, e]) :: k) vs m) m
    (V.own γ s h) k vs (Library.Unique.replaced V γ m s h none)

Theseus.Library.Unique.get_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Get p Library.Unique.concrete

Theseus.Library.Unique.release_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Release p Library.Unique.concrete

Theseus.Library.Unique.reset_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Reset p Library.Unique.concrete

Theseus.Library.Unique.assign_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Assign p Library.Unique.concrete

Theseus.Library.Unique.self_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.SelfAssign p Library.Unique.concrete

Theseus.Library.Unique.linkA : Header.Linked Library.Unique.library Library.Unique.programA

Theseus.Library.Unique.linkB : Header.Linked Library.Unique.library Library.Unique.programB

Theseus.Library.Unique.witnessA : OutcomeOf Library.Unique.programA (Outcome.normal 42)

Theseus.Library.Unique.witnessB : OutcomeOf Library.Unique.programB (Outcome.normal 20)

Theseus.Library.Unique.historyA :
  ∃ a,
    AllocationTrace.Projection Library.Unique.programA Policy.all (initial Library.Unique.programA)
      [AllocationTrace.Event.acquire { block := a, array := false, extent := 1 },
        AllocationTrace.Event.release { block := a, array := false, extent := 1 }, AllocationTrace.Event.boundary []]
      (State.final (Outcome.normal 42))

Theseus.Library.Unique.historyB :
  ∃ a b c,
    a ≠ b ∧
      a ≠ c ∧
        b ≠ c ∧
          AllocationTrace.Projection Library.Unique.programB Policy.all (initial Library.Unique.programB)
            [AllocationTrace.Event.acquire { block := a, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := b, array := false, extent := 1 },
              AllocationTrace.Event.release { block := a, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := c, array := false, extent := 1 },
              AllocationTrace.Event.release { block := c, array := false, extent := 1 },
              AllocationTrace.Event.release { block := b, array := false, extent := 1 },
              AllocationTrace.Event.boundary []]
            (State.final (Outcome.normal 20))
```

## Reachability and recursive list ownership

```lean
Theseus.Library.IntList.separated.reverse {xs : List Library.IntList.Node} (h : Library.IntList.separated xs) :
  Library.IntList.separated xs.reverse

Theseus.Library.IntList.separated.nodup {xs : List Library.IntList.Node} (h : Library.IntList.separated xs) :
  (List.map Library.IntList.Node.root xs).Nodup

Theseus.Library.IntList.separated.join {xs ys : List Library.IntList.Node} (h : Library.IntList.separated xs)
  (g : Library.IntList.separated ys) (d : Library.IntList.apart xs ys) : Library.IntList.separated (xs ++ ys)

Theseus.Library.IntList.reverse_identity (xs : List Library.IntList.Node) :
  List.map Library.IntList.Node.root xs.reverse = (List.map Library.IntList.Node.root xs).reverse ∧
    List.map Library.IntList.Node.value xs.reverse = (List.map Library.IntList.Node.value xs).reverse

Theseus.Library.IntList.reverse_progress (n : Library.IntList.Node) (todo done : List Library.IntList.Node) :
  (n :: todo).reverse ++ done = todo.reverse ++ n :: done

Theseus.Library.IntList.Chain.finite {m : Memory} {xs : List Library.IntList.Node} {b : Addr} {k : Nat}
  (h : Library.IntList.Chain m xs) (p : Library.IntList.Path m k (Library.IntList.top xs) b) : k ≤ xs.length

Theseus.Library.IntList.Chain.to_null {m : Memory} {xs : List Library.IntList.Node} (h : Library.IntList.Chain m xs) :
  Library.IntList.Path m xs.length (Library.IntList.top xs) Addr.null

Theseus.Library.IntList.Chain.reachable {m : Memory} {xs : List Library.IntList.Node} {b : Addr}
  (h : Library.IntList.Chain m xs) : Library.IntList.reaches m (Library.IntList.top xs) b ↔ ∃ n, n ∈ xs ∧ n.loc = b

Theseus.Library.IntList.Chain.no_cycle {m : Memory} {n : Library.IntList.Node} {xs : List Library.IntList.Node}
  {k : Nat} (h : Library.IntList.Chain m xs) (sep : Library.IntList.separated xs) (mem : n ∈ xs) :
  ¬Library.IntList.Path m (k + 1) n.loc n.loc

Theseus.Library.IntList.Chain.acyclic {m : Memory} {xs : List Library.IntList.Node} {a : Addr} {k : Nat}
  (h : Library.IntList.Chain m xs) (sep : Library.IntList.separated xs)
  (reach : Library.IntList.reaches m (Library.IntList.top xs) a) : ¬Library.IntList.Path m (k + 1) a a

Theseus.Library.IntList.Ready.reachable {m : Memory} {xs : List Library.IntList.Node} {a : Addr}
  {s : Library.IntList.Site} (h : Library.IntList.Ready m s xs) :
  Library.IntList.reaches m (Library.IntList.top xs) a ↔ ∃ n, n ∈ xs ∧ n.loc = a

Theseus.Library.IntList.Ready.acyclic {m : Memory} {xs : List Library.IntList.Node} {a : Addr} {k : Nat}
  {s : Library.IntList.Site} (h : Library.IntList.Ready m s xs)
  (reach : Library.IntList.reaches m (Library.IntList.top xs) a) : ¬Library.IntList.Path m (k + 1) a a

Theseus.Library.IntList.Ready.distinct_nodes {m : Memory} {xs : List Library.IntList.Node} {s : Library.IntList.Site}
  (h : Library.IntList.Ready m s xs) : (List.map Library.IntList.Node.root xs).Nodup

Theseus.Library.IntList.Layout.bound {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} (h : Library.IntList.Layout m s xs phase) : s.root + 1 < m.blocks.size

Theseus.Library.IntList.Layout.owned {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} {j : Nat} (h : Library.IntList.Layout m s xs phase) (mem : Library.IntList.footprint s xs j) :
  j < m.blocks.size

Theseus.Library.IntList.Layout.transport {m out : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} (h : Library.IntList.Layout m s xs phase)
  (keep : ∀ (j : Nat), Library.IntList.footprint s xs j → out.blocks[j]? = m.blocks[j]?) :
  Library.IntList.Layout out s xs phase

Theseus.Library.IntList.Ready.transport {m out : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} (h : Library.IntList.Ready m s xs phase)
  (keep : ∀ (j : Nat), Library.IntList.footprint s xs j → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) : Library.IntList.Ready out s xs phase

Theseus.Library.IntList.representation.tickets_iff {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {γ : Iris.GName} : Library.IntList.representation γ s xs ⊣⊢ Logic.tickets γ (Library.IntList.resources s xs)

Theseus.Library.IntList.representation.disjoint {s t : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  {γ : Iris.GName} :
  Library.IntList.representation γ s xs ∗ Library.IntList.representation γ t ys ⊢
    ⌜∀ (j : Nat), Library.IntList.footprint s xs j → ¬Library.IntList.footprint t ys j⌝

Theseus.Library.IntList.resources.unique {s : Library.IntList.Site} {xs : List Library.IntList.Node} :
  (List.map Prod.fst (Library.IntList.resources s xs)).Nodup ↔
    Library.IntList.separated xs ∧ ∀ (j : Nat), s.owns j → ¬Library.IntList.inside xs j

Theseus.Library.IntList.resources.valid {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {k : Logic.Key} {e : Logic.Entry} {phase : Phase} (h : Library.IntList.Ready m s xs phase)
  (mem : (k, e) ∈ Library.IntList.resources s xs) : Logic.Indexed.Valid m k e

Theseus.Library.IntList.resources.covers {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} (l : Library.IntList.Layout m s xs phase) :
  Logic.Indexed.Covers m (Library.IntList.resources s xs) (Library.IntList.footprint s xs)

Theseus.Library.IntList.representation.ready {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {γ : Iris.GName} {phase : Phase} (l : Library.IntList.Layout m s xs phase) :
  Logic.Indexed.heap γ m ∗ Library.IntList.representation γ s xs ⊢ ⌜Library.IntList.Ready m s xs phase⌝

Theseus.Library.IntList.representation.acyclic {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {γ : Iris.GName} (l : Library.IntList.Layout m s xs) :
  Logic.Indexed.heap γ m ∗ Library.IntList.representation γ s xs ⊢
    ⌜∀ (a : Addr),
        Library.IntList.reaches m (Library.IntList.top xs) a → ∀ (k : Nat), ¬Library.IntList.Path m (k + 1) a a⌝

Theseus.Library.IntList.representation.finite {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {γ : Iris.GName} (l : Library.IntList.Layout m s xs) :
  Logic.Indexed.heap γ m ∗ Library.IntList.representation γ s xs ⊢
    ⌜(∀ (a : Addr) (k : Nat), Library.IntList.Path m k (Library.IntList.top xs) a → k ≤ xs.length) ∧
        Library.IntList.Path m xs.length (Library.IntList.top xs) Addr.null⌝

Theseus.Library.IntList.representation.exchange {m out : Memory} {s : Library.IntList.Site}
  {xs ys : List Library.IntList.Node} {phase : Phase} {γ : Iris.GName} (l : Library.IntList.Layout m s xs phase)
  (post : Library.IntList.Ready out s ys phase)
  (source : ∀ (j : Nat), Library.IntList.inside ys j → Library.IntList.inside xs j ∨ m.blocks.size ≤ j)
  (preserve : ∀ (j : Nat), j < m.blocks.size → ¬Library.IntList.footprint s xs j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Library.IntList.representation γ s xs ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.IntList.representation γ s ys)

Theseus.Library.IntList.representation.retire {m out : Memory} {s : Library.IntList.Site}
  {xs : List Library.IntList.Node} {γ : Iris.GName} (l : Library.IntList.Layout m s xs)
  (preserve : ∀ (j : Nat), j < m.blocks.size → ¬Library.IntList.footprint s xs j → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.IntList.representation γ s xs ⊢ |==> Logic.Indexed.heap γ out

Theseus.Library.IntList.Inside.read {p : Program} {m : Memory} {s : Library.IntList.Site} {a : Addr} {phase : Phase}
  (h : Library.IntList.Inside m s a phase) (pos : String) :
  Logic.Eval p (Library.IntList.Source.read pos) m (Value.ptr a) m

Theseus.Library.IntList.Inside.write {p : Program} {m : Memory} {s : Library.IntList.Site} {a b : Addr} {phase : Phase}
  {e : Expr} (h : Library.IntList.Inside m s a phase) (pos : String) (rhs : Logic.Eval p e m (Value.ptr b) m) :
  Logic.Exec p (Library.IntList.Source.assign pos (Library.IntList.Source.head pos) e) m
    (Logic.Indexed.put m s.field (s.member (Value.ptr a)) (Value.ptr b))

Theseus.Library.IntList.NodeAt.read_next {p : Program} {m : Memory} {b : Addr} {n : Library.IntList.Node}
  (h : Library.IntList.NodeAt m n b) (pos id : String)
  (ptr : Logic.Eval p (Library.IntList.Source.readVar pos id) m (Value.ptr n.loc) m) :
  Logic.Eval p (Library.IntList.Source.next pos id) m (Value.ptr b) m

Theseus.Library.IntList.NodeAt.read_value {p : Program} {m : Memory} {b : Addr} {n : Library.IntList.Node}
  (h : Library.IntList.NodeAt m n b) (pos id : String)
  (ptr : Logic.Eval p (Library.IntList.Source.readVar pos id) m (Value.ptr n.loc) m) :
  Logic.Eval p
    (Expr.cast (Library.IntList.Source.info pos Ty.int) "LValueToRValue"
      (Library.IntList.Source.select pos id "d2" Ty.int))
    m (Value.num n.value) m

Theseus.Library.IntList.empty {p : Program} {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m) (hd : gather order stack = ([Value.ptr s.loc], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.emptyName order :: k) stack m)
    (State.live k (boolean xs.isEmpty :: vs) (Library.Method.padded m 1))

Theseus.Library.IntList.pop_start {p : Program} {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {a : Addr} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc a], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 1 ≤ 2 ^ 31)
  (valid : ∃ b, m.element a = Except.ok b) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.popName order :: k) stack m)
    (State.live
      (Instr.choose Library.IntList.Source.popTest.info [Instr.exec (Stmt.block [Library.IntList.Source.popFail])]
            [Instr.exec Stmt.skip] ::
          List.map Instr.exec Library.IntList.Source.popSuccess ++
        Library.IntList.exitCode Library.IntList.popName Ty.bool k)
      (boolean xs.isEmpty :: vs) (Library.IntList.localMem s (Library.Method.Arg.ref "d6" a) m))

Theseus.Library.IntList.pop_empty {p : Program} {m : Memory} {s : Library.IntList.Site} {a : Addr} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s []) (g : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc a], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 1 ≤ 2 ^ 31)
  (valid : ∃ b, m.element a = Except.ok b) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.popName order :: k) stack m)
    (State.live k (boolean false :: vs) (Library.Method.padded m 1))

Theseus.Library.IntList.Source.record_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.cls) p.records = some Library.IntList.Source.record

Theseus.Library.IntList.Source.element_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.nodeCls) p.records = some Library.IntList.Source.element

Theseus.Library.IntList.Source.ctor_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.ctorName) p.funcs = some Library.IntList.Source.ctor

Theseus.Library.IntList.Source.nodeCtor_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.nodeCtorName) p.funcs = some Library.IntList.Source.nodeCtor

Theseus.Library.IntList.Source.empty_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.emptyName) p.funcs = some Library.IntList.Source.empty

Theseus.Library.IntList.Source.push_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.pushName) p.funcs = some Library.IntList.Source.push

Theseus.Library.IntList.Source.pop_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.popName) p.funcs = some Library.IntList.Source.pop

Theseus.Library.IntList.Source.reverse_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.reverseName) p.funcs = some Library.IntList.Source.reverse

Theseus.Library.IntList.Source.clear_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.clearName) p.funcs = some Library.IntList.Source.clear

Theseus.Library.IntList.Source.destroy_def {p : Program} (h : Header.Linked Library.IntList.library p) :
  List.find? (fun x => x.name == Library.IntList.dtorName) p.funcs = some Library.IntList.Source.destroy

Theseus.Logic.Indexed.Method.observer {σ : Type} {c : Logic.Indexed.View σ} {p : Program} {name : String} {args : Stack}
  {x : σ} {value : Value} {cost : Nat} {ready : Memory → Prop} (X : Iris.GName → Logic.Assertion)
  (runtime : ∀ {m : Memory}, c.live m → m.constantFloor = none)
  (preserve : ∀ {m out : Memory}, c.live m → (Logic.Indexed.Changes m out cost fun x => False) → c.live out)
  (read : ∀ {γ : Iris.GName} {m : Memory}, c.live m → Logic.Indexed.heap γ m ∗ c.own γ x ∗ X γ ⊢ ⌜ready m⌝)
  (run :
    ∀ {m : Memory} (i : Info) (order : List Nat) (stack vs : Stack) (k : Code),
      c.live m →
        ready m →
          gather order stack = (Value.ptr c.loc :: args, vs) →
            Logic.Object.Ordinary k →
              m.blocks.size + cost ≤ 2 ^ 31 →
                Logic.To p (State.live (Instr.invoke i name order :: k) stack m)
                  (State.live k (value :: vs) { blocks := Logic.Object.holes m.blocks cost, scopes := m.scopes })) :
  Logic.Indexed.Method p name c args x x value cost (fun x => False) X X

Theseus.Library.Ring.Counts.read {s : Library.Ring.Counts} {m : Memory} {n cap : Nat} {γ : Iris.GName}
  {X : Iris.GName → Logic.Assertion} (h : s.live m) :
  Logic.Indexed.heap γ m ∗ s.own γ (n, cap) ∗ X γ ⊢ ⌜s.ready m n cap⌝

Theseus.Library.Ring.Counts.size_spec {s : Library.Ring.Counts} {n cap : Nat} {p : Program}
  (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Counts.Observer p s n cap Library.Ring.sizeName (Value.num ↑n)

Theseus.Library.Ring.Counts.capacity_spec {s : Library.Ring.Counts} {n cap : Nat} {p : Program}
  (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Counts.Observer p s n cap Library.Ring.capacityName (Value.num ↑cap)

Theseus.Library.Ring.Counts.empty_spec {s : Library.Ring.Counts} {n cap : Nat} {p : Program}
  (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Counts.Observer p s n cap Library.Ring.emptyName (boolean (↑n == 0))

Theseus.Library.Ring.Counts.full_spec {s : Library.Ring.Counts} {n cap : Nat} {p : Program}
  (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Counts.Observer p s n cap Library.Ring.fullName (boolean (↑n == ↑cap))

Theseus.Library.Ring.Example.reached :
  ∃ i k,
    Reaches Library.Ring.window Policy.all (initial Library.Ring.window)
      (State.live (Instr.invoke i Library.Ring.emptyName [0] :: k) [Value.ptr Library.Ring.Example.counts.loc]
        Library.Ring.Example.memory)

Theseus.Library.Ring.Example.live : Library.Ring.Example.counts.live Library.Ring.Example.memory

Theseus.Library.Ring.Example.ready : Library.Ring.Example.counts.ready Library.Ring.Example.memory 0 3

Theseus.Library.Ring.Example.issue {γ : Iris.GName} :
  Logic.Indexed.heap γ { } ⊢
    |==> (Logic.Indexed.heap γ Library.Ring.Example.memory ∗ Library.Ring.Example.counts.own γ (0, 3))

Theseus.Library.Ring.Example.empty :
  Library.Ring.Observation Library.Ring.window Library.Ring.Example.memory Library.Ring.Example.counts.loc
    Library.Ring.emptyName (Value.num 1)

Theseus.Library.Ring.Example.reject_nonempty : ¬Library.Ring.Example.counts.ready Library.Ring.Example.memory 1 3

Theseus.Library.Ring.witnessWindow : OutcomeOf Library.Ring.window (Outcome.normal 20)

Theseus.Library.Ring.witnessWeighted : OutcomeOf Library.Ring.weighted (Outcome.normal 50)

Theseus.Library.Ring.reject_preserved_front : ¬∀ (o : Outcome), OutcomeOf Library.Ring.window o → o = Outcome.normal 3

Theseus.Library.Ring.reject_first_four : ¬∀ (o : Outcome), OutcomeOf Library.Ring.weighted o → o = Outcome.normal 30
```

## Disposal and lexical cleanup

```lean
Theseus.Library.Unique.Destructor.run {m : Memory} {s : Library.Unique.Site} {p : Program} {q : Library.Unique.Point}
  {k : Code} {vs : Stack} (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Ready m s q)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy Library.Unique.dtorName (Value.loc s.loc) :: k) vs m)
    (State.live (Instr.destroyMembers (Value.loc s.loc) :: Instr.barrier :: k) vs
      (Library.Unique.Destructor.after m s q))
    [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := Library.Unique.dtorName }]

Theseus.Library.Unique.Destructor.end_path {m : Memory} {s : Library.Unique.Site} {p : Program}
  {q : Library.Unique.Point} {k : Code} {vs : Stack} (h : Library.Unique.Ready m s q) :
  Logic.To p
    (State.live (Instr.destroyMembers (Value.loc s.loc) :: Instr.barrier :: k) vs
      (Library.Unique.Destructor.after m s q))
    (State.live k vs
      (Library.Unique.Destructor.clear
        (Library.Unique.Destructor.finishMember (Library.Unique.Destructor.after m s q) s q) s))

Theseus.Library.Unique.Destructor.end_post {m : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Ready m s q) :
  Library.Unique.Destroyed s q m
    (Library.Unique.Destructor.clear
      (Library.Unique.Destructor.finishMember (Library.Unique.Destructor.after m s q) s q) s)

Theseus.Library.Unique.destroy {m : Memory} {s : Library.Unique.Site} {p : Program} {q : Library.Unique.Point}
  {k : Code} {vs : Stack} (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Ready m s q)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.destroy Library.Unique.dtorName (Value.loc s.loc) :: k) vs m)
        (State.live k vs out)
        [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := Library.Unique.dtorName }] ∧
      Library.Unique.Destroyed s q m out

Theseus.Library.Unique.retire {γ : Iris.GName} {m out : Memory} {s : Library.Unique.Site} {h : Library.Unique.Holding}
  (valid : Library.Unique.concrete.valid m s h) (gone : Library.Unique.Destroyed s (Library.Unique.targetOf h) m out) :
  Logic.Indexed.heap γ m ∗ Library.Unique.concrete.own γ s h ⊢ |==> Logic.Indexed.heap γ out

Theseus.Library.Unique.destroy_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Destroy p Library.Unique.concrete

Theseus.Library.Unique.Target.absent {m : Memory} {j : Nat} (h : Library.Unique.Target m (some j))
  (gone : m.blocks[j]? = some none) : False

Theseus.Library.Unique.Target.iff_same {m out : Memory} {j : Nat} (eq : out.blocks[j]? = m.blocks[j]?) :
  Library.Unique.Target out (some j) ↔ Library.Unique.Target m (some j)

Theseus.Library.Unique.Flow.refl (m : Memory) : Library.Unique.Flow m m []

Theseus.Library.Unique.Flow.trans {m mid out : Memory} {xs ys : List Nat} (a : Library.Unique.Flow m mid xs)
  (b : Library.Unique.Flow mid out ys) : Library.Unique.Flow m out (xs ++ ys)

Theseus.Library.Unique.Flow.exactly_once {m out : Memory} {xs : List Nat} {j : Nat} (a : Library.Unique.Flow m out xs)
  (target : Library.Unique.Target m (some j)) (done : ¬Library.Unique.Target out (some j)) : List.count j xs = 1

Theseus.Library.Unique.Flow.still_owned {m out : Memory} {xs : List Nat} {j : Nat} (a : Library.Unique.Flow m out xs)
  (live : Library.Unique.Target out (some j)) : ¬j ∈ xs

Theseus.Library.Unique.Flow.append {m out : Memory} (size : m.blocks.size ≤ out.blocks.size)
  (other : ∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : Library.Unique.Flow m out []

Theseus.Library.Unique.allocated_flow {m out : Memory} {x : Int}
  (a : Library.Dynamic.Allocated m out false 1 (some [x])) : Library.Unique.Flow m out []

Theseus.Library.Unique.Flow.change {m out : Memory} {q : Library.Unique.Point} {W : Nat → Prop}
  (size : m.blocks.size ≤ out.blocks.size) (target : Library.Unique.Target m q) (a : Library.Unique.Private m W)
  (b : Library.Unique.Missing out W)
  (other : ∀ (j : Nat), j < m.blocks.size → ¬W j → q ≠ some j → out.blocks[j]? = m.blocks[j]?)
  (freed : ∀ (j : Nat), q = some j → out.blocks[j]? = some none) : Library.Unique.Flow m out (Option.toList q)

Theseus.Library.Unique.Post.flow {m out : Memory} {q : Library.Unique.Point} {cost : Nat} {W : Nat → Prop}
  (h : Library.Unique.Post m out cost W q) (target : Library.Unique.Target m q) (a : Library.Unique.Private m W)
  (b : Library.Unique.Private out W) : Library.Unique.Flow m out (Option.toList q)

Theseus.Library.Unique.Destroyed.flow {m out : Memory} {s : Library.Unique.Site} {q : Library.Unique.Point}
  (h : Library.Unique.Destroyed s q m out) (target : Library.Unique.Target m q)
  (a : Library.Unique.Private m s.ownsBlock) : Library.Unique.Flow m out (Option.toList q)

Theseus.Library.Unique.Created.flow {m out : Memory} {cost : Nat} {W : Nat → Prop} {V : Library.Unique.View}
  {f : Library.Unique.Fresh} (h : Library.Unique.Created f m out cost W) (pending : Library.Unique.Pending f m)
  (live : V.live out (f.site m)) (a : Library.Unique.Private m W) (b : Library.Unique.Private out W) :
  Library.Unique.Flow m out []

Theseus.Library.Unique.View.private_blocks {m : Memory} {s : Library.Unique.Site} (V : Library.Unique.View)
  (h : V.live m s) : Library.Unique.Private m s.ownsBlock

Theseus.Library.Unique.View.away {γ : Iris.GName} {a b : Library.Unique.Item} (V : Library.Unique.View) :
  V.own γ a.site a.held ∗ V.own γ b.site b.held ⊢ ⌜a.Away b⌝

Theseus.Library.Unique.View.away_all {γ : Iris.GName} {a : Library.Unique.Item} {xs : List Library.Unique.Item}
  (V : Library.Unique.View) : V.items γ (a :: xs) ⊢ ⌜∀ (b : Library.Unique.Item), b ∈ xs → a.Away b⌝

Theseus.Library.Unique.Item.bound {m : Memory} {V : Library.Unique.View} {a : Library.Unique.Item} {j : Nat}
  (ok : V.valid m a.site a.held) (mem : a.owns j) : j < m.blocks.size

Theseus.Library.Unique.Item.disjoint {m : Memory} {V : Library.Unique.View} {a b : Library.Unique.Item} {j : Nat}
  (l : V.valid m a.site a.held) (r : V.valid m b.site b.held) (away : a.Away b) (first : a.owns j) (second : b.owns j) :
  False

Theseus.Library.Unique.View.keep {m out : Memory} {a : Library.Unique.Item} (V : Library.Unique.View)
  (ok : V.valid m a.site a.held) (same : ∀ (j : Nat), a.owns j → out.blocks[j]? = m.blocks[j]?) :
  V.valid out a.site a.held

Theseus.Library.Unique.View.remaining {m out : Memory} {a : Library.Unique.Item} {xs : List Library.Unique.Item}
  (V : Library.Unique.View) (live : V.liveItems m (a :: xs)) (away : ∀ (b : Library.Unique.Item), b ∈ xs → a.Away b)
  (gone : Library.Unique.Destroyed a.site (Library.Unique.targetOf a.held) m out) : V.liveItems out xs

Theseus.Library.Unique.Cleared.cons {m mid out : Memory} {a : Library.Unique.Item} {xs : List Library.Unique.Item}
  {V : Library.Unique.View} (live : V.valid m a.site a.held)
  (head : Library.Unique.Destroyed a.site (Library.Unique.targetOf a.held) m mid)
  (tail : Library.Unique.Cleared xs mid out) : Library.Unique.Cleared (a :: xs) m out

Theseus.Library.Unique.Cleared.once {m out : Memory} {xs : List Library.Unique.Item} {j : Nat}
  (h : Library.Unique.Cleared xs m out) (target : Library.Unique.Target m (some j)) (own : Library.Unique.owns xs j) :
  List.count j (Library.Unique.disposeList xs) = 1

Theseus.Library.Unique.Cleared.survivor {m out : Memory} {xs : List Library.Unique.Item} {j : Nat} {b : Block}
  (h : Library.Unique.Cleared xs m out) (alive : out.blocks[j]? = some (some b)) :
  m.blocks[j]? = some (some b) ∧ ¬Library.Unique.owns xs j

Theseus.Library.Unique.Cleared.empty {m out : Memory} {xs : List Library.Unique.Item}
  (h : Library.Unique.Cleared xs m out)
  (cover : ∀ (j : Nat) (b : Block), m.blocks[j]? = some (some b) → Library.Unique.owns xs j) (j : Nat) (b : Block) :
  out.blocks[j]? ≠ some (some b)

Theseus.Library.Unique.Destroy.all {m : Memory} {xs : List Library.Unique.Item} {V : Library.Unique.View}
  {γ : Iris.GName} {p : Program} {k : Code} {vs : Stack} (spec : Library.Unique.Destroy p V) (live : V.liveItems m xs)
  (room : m.blocks.size + xs.length ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Library.Unique.teardown xs ++ k) vs m) m (V.items γ xs) k vs fun e out ev =>
    iprop(⌜e = Logic.Exit.fall ∧ ev = Library.Unique.entries xs ∧ Library.Unique.Cleared xs m out⌝)

Theseus.Library.Unique.Fresh.lexical {xs : List Library.Unique.Item} (f : Library.Unique.Fresh)
  (sc : f.sc = Library.Unique.lexical xs) (before : ∀ (a : Library.Unique.Item), a ∈ xs → a.site.root < f.bs.size)
  (m : Memory) (h : Library.Unique.Holding) :
  f.scheduled = Library.Unique.lexical ({ site := f.site m, held := h } :: xs)

Theseus.Library.Unique.View.actions {m : Memory} {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {rest : List Scope} (live : V.liveItems m xs) (sc : m.scopes = Library.Unique.lexical xs :: rest) :
  m.actions = (Library.Unique.lexical xs).exits

Theseus.Library.Unique.View.leave {m : Memory} {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {rest : List Scope} {p : Program} {k : Code} {vs : Stack} (live : V.liveItems m xs)
  (sc : m.scopes = Library.Unique.lexical xs :: rest) :
  Logic.To p (State.live (Instr.leave :: k) vs m) (State.live (Library.Unique.teardown xs ++ Instr.expire :: k) vs m)

Theseus.Library.Unique.Cleared.leave {m out : Memory} {xs : List Library.Unique.Item} {rest : List Scope}
  (cleared : Library.Unique.Cleared xs m out) (sc : m.scopes = Library.Unique.lexical xs :: rest) :
  out.leave = { blocks := out.blocks, scopes := rest }

Theseus.Library.Unique.Destroy.leave {m : Memory} {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {rest : List Scope} {p : Program} {k : Code} {vs : Stack} {γ : Iris.GName} (spec : Library.Unique.Destroy p V)
  (live : V.liveItems m xs) (sc : m.scopes = Library.Unique.lexical xs :: rest)
  (runtime : { blocks := m.blocks, scopes := rest }.constantFloor = none) (room : m.blocks.size + xs.length ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Instr.leave :: k) vs m) m (V.items γ xs) k vs fun e out ev =>
    iprop(⌜e = Logic.Exit.fall ∧
          ev = Library.Unique.entries xs ∧
            ∃ mid, Library.Unique.Cleared xs m mid ∧ out = { blocks := mid.blocks, scopes := rest }⌝)
```

## Automatic destinations and constructor entry

```lean
Theseus.Library.Unique.Fresh.pending {f : Library.Unique.Fresh} (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) : Library.Unique.Pending f f.destination

Theseus.Library.Unique.Fresh.prior (f : Library.Unique.Fresh) {j : Nat} (lt : j < f.bs.size) :
  f.destination.blocks[j]? = f.bs[j]?

Theseus.Library.Unique.Fresh.begin_arg {f : Library.Unique.Fresh} {p : Program} {i : Info} {k : Code} {vs : Stack}
  {ctor : String} {e : Expr} (room : f.bs.size < 2 ^ 31) :
  Logic.To p (State.live (Instr.exec (f.stmt i ctor [e]) :: k) vs f.before)
    (State.live (Instr.eval e :: f.tail i ctor k) vs f.destination)

Theseus.Library.Unique.Fresh.begin_empty {f : Library.Unique.Fresh} {p : Program} {i : Info} {k : Code} {vs : Stack}
  (room : f.bs.size < 2 ^ 31) :
  Logic.To p (State.live (Instr.exec (f.stmt i Library.Unique.emptyName []) :: k) vs f.before)
    (State.live (f.emptyTail i k) vs f.destination)

Theseus.Library.Unique.Fresh.flow (f : Library.Unique.Fresh) : Library.Unique.Flow f.before f.destination []

Theseus.Library.Unique.Pending.outside {f : Library.Unique.Fresh} {m : Memory} {j : Nat}
  (h : Library.Unique.Pending f m) (target : Library.Unique.Target m (some j)) : j ≠ f.bs.size

Theseus.Library.Unique.Pending.created {f : Library.Unique.Fresh} {m : Memory} (h : Library.Unique.Pending f m)
  (q : Library.Unique.Point) (n : Nat) : Library.Unique.Created f m (f.published m q n) (1 + n) fun x => False

Theseus.Library.Unique.Pending.published_ready {f : Library.Unique.Fresh} {m : Memory} {q : Library.Unique.Point}
  (h : Library.Unique.Pending f m) (target : Library.Unique.Target m q) (n : Nat) :
  Library.Unique.Ready (f.published m q n) (f.site m) q

Theseus.Library.Unique.Pending.beginRecord {f : Library.Unique.Fresh} {m : Memory} {p : Program}
  (h : Library.Unique.Pending f m) (room : m.blocks.size < 2 ^ 31) :
  m.beginRecord Library.Unique.Source.record.fields (some Library.Unique.ty) p.records none none false (some f.loc) =
    Except.ok (f.started m, Value.loc f.loc)

Theseus.Library.Unique.Fresh.launch {p : Program} {f : Library.Unique.Fresh} {m : Memory} {arg : Library.Method.Arg}
  {fn : String} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {e : Expr}
  (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Pending f m) (type : i.ty = Library.Unique.ty)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := Library.Unique.Source.receiver :: arg.params, result := Ty.void,
          body := Library.Unique.Source.ctor e, nonThrowing := true })
  (name : fn = Library.Unique.emptyName ∨ fn = Library.Unique.adoptName ∨ fn = Library.Unique.moveName)
  (hd : gather order stack = (arg.values, vs)) (valid : Library.Method.Arg.valid (f.started m) arg)
  (room : m.blocks.size + 1 + arg.cost ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.construct i fn order :: Instr.initLocal i f.binding f.loc :: k) stack m)
    (State.live (Instr.exec (Stmt.fieldInit Library.Unique.Source.data e) :: f.fieldTail i fn k) vs
      (Library.Method.frame Library.Unique.cls f.loc arg (f.started m)))

Theseus.Library.Unique.Fresh.store {p : Program} {f : Library.Unique.Fresh} {m : Memory} {arg : Library.Method.Arg}
  {n : Nat} {k : Code} {vs : Stack} {q : Library.Unique.Point} {i : Info} (h : Library.Unique.Pending f m)
  (distinct : arg.distinct) :
  Logic.To p
    (State.live (Instr.initField i none Library.Unique.Source.data :: k) (Library.Unique.ptr q :: vs)
      (f.localFrame m arg n))
    (State.live k vs (Library.Method.padded (Library.Method.frame Library.Unique.cls f.loc arg (f.initialized m q)) n))

Theseus.Library.Unique.Fresh.issue {γ : Iris.GName} {f : Library.Unique.Fresh} (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) :
  Logic.Indexed.heap γ f.before ⊢ |==> (Logic.Indexed.heap γ f.destination ∗ Library.Unique.reservation γ f)

Theseus.Library.Unique.Pending.covers {f : Library.Unique.Fresh} {m : Memory} (h : Library.Unique.Pending f m) :
  Logic.Indexed.Covers m (Library.Unique.reserveKeys f) fun x => x = f.bs.size

Theseus.Library.Unique.handle.create {γ : Iris.GName} {f : Library.Unique.Fresh} {m out : Memory}
  {q : Library.Unique.Point} {n : Nat} (h : Library.Unique.Pending f m)
  (post : Library.Unique.Created f m out n fun x => False) (ok : Library.Unique.Ready out (f.site m) q) :
  Logic.Indexed.heap γ m ∗ Library.Unique.reservation γ f ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Unique.handle γ (f.site m) q)

Theseus.Library.Unique.handle.create_move {γ : Iris.GName} {f : Library.Unique.Fresh} {m out : Memory}
  {q : Library.Unique.Point} {d : Library.Unique.Site} (h : Library.Unique.Pending f m)
  (old : Library.Unique.Layout m d) (before : d.member < f.bs.size)
  (post : Library.Unique.Created f m out 4 fun x => x = d.member) (ok : Library.Unique.Ready out (f.site m) q)
  (empty : Library.Unique.Ready out d none) :
  Logic.Indexed.heap γ m ∗ Library.Unique.reservation γ f ∗ Library.Unique.handle γ d q ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Unique.handle γ (f.site m) q ∗ Library.Unique.handle γ d none)
```

## Popping and clearing owned nodes

```lean
Theseus.Library.IntList.erase.dead {m : Memory} {n : Library.IntList.Node} {j : Nat}
  (bound : n.root + 2 < m.blocks.size) (inside : n.owns j) : (Library.IntList.erase m n).blocks[j]? = some none

Theseus.Library.IntList.erase.other {m : Memory} {n : Library.IntList.Node} {j : Nat} (outside : ¬n.owns j) :
  (Library.IntList.erase m n).blocks[j]? = m.blocks[j]?

Theseus.Library.IntList.destroy_member {p : Program} {m : Memory} {a : Addr} {k : Code} {vs : Stack} {t : Ty}
  {v : Value} {offset root : Nat} (nz : a.block ≠ 0)
  (present : m.blocks[a.block]? = some (some (Library.IntList.memberBlock root offset t v)))
  (scalar : Memory.scalarElement t = true) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc a) :: k) vs m)
    (State.live k vs
      (Library.IntList.replace m a.block (Library.IntList.ended (Library.IntList.memberBlock root offset t v))))

Theseus.Library.IntList.release_node {m : Memory} {n : Library.IntList.Node} {x y : Value}
  (header : m.blocks[n.root]? = some (some n.dying))
  (data : m.blocks[n.data.block]? = some (some (Library.IntList.ended (n.payload x))))
  (next : m.blocks[n.next.block]? = some (some (Library.IntList.ended (n.link y)))) :
  m.finishDestruction (Value.loc n.loc) = Library.IntList.erase m n

Theseus.Library.IntList.NodeAt.free {p : Program} {m : Memory} {n : Library.IntList.Node} {a : Addr} {k : Code}
  {vs : Stack} {i : Info} (h : Library.IntList.NodeAt m n a) :
  Logic.To p (State.live (Instr.free i false :: k) (Value.ptr n.loc :: vs) m)
    (State.live k (Value.unit :: vs) (Library.IntList.erase m n))

Theseus.Library.IntList.NodeAt.delete {p : Program} {m : Memory} {n : Library.IntList.Node} {a : Addr} {i : Info}
  {e : Expr} (h : Library.IntList.NodeAt m n a) (ptr : Logic.Eval p e m (Value.ptr n.loc) m) :
  Logic.Eval p (Expr.deleteObj i false e) m Value.unit (Library.IntList.erase m n)

Theseus.Library.IntList.clear_step {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} {phase : Phase} {p : Program} {holes : Nat}
  (h : Library.IntList.Ready m s (n :: xs) phase) (ok : phase = Phase.live ∨ phase = Phase.destroying)
  (space : m.blocks.size + 1 + holes < 2 ^ 31) :
  Logic.Exec p (Stmt.block Library.IntList.Source.clearSteps) (Library.IntList.outer m s holes).enter
    (Library.IntList.outer (Library.IntList.detach m s n xs) s (holes + 1)).enter

Theseus.Library.IntList.clear_loop {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} {holes : Nat} {p : Program} {k : Code} {vs : Stack} (h : Library.IntList.Ready m s xs phase)
  (ok : phase = Phase.live ∨ phase = Phase.destroying) (g : Library.IntList.Guarded m)
  (space : m.blocks.size + 1 + holes + xs.length ≤ 2 ^ 31) :
  Logic.To p (State.live (Theseus.Library.IntList.test✝ ++ k) vs (Library.IntList.outer m s holes).enter)
    (State.live k vs (Library.IntList.outer (Library.IntList.drain m s xs) s (holes + xs.length)).enter)

Theseus.Library.IntList.clear {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {phase : Phase}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs phase)
  (ok : phase = Phase.live ∨ phase = Phase.destroying) (g : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc)
  (space : m.blocks.size + 1 + xs.length ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.clearName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.IntList.cleared m s xs))

Theseus.Library.IntList.Ready.cleared {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} (h : Library.IntList.Ready m s xs phase) :
  Library.IntList.Ready (Library.IntList.cleared m s xs) s [] phase

Theseus.Library.IntList.Ready.clear_exact {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} {j : Nat} (h : Library.IntList.Ready m s xs phase) :
  (∃ b, m.blocks[j]? = some (some b)) ∧ (Library.IntList.cleared m s xs).blocks[j]? = some none ↔
    ∃ a, Library.IntList.reaches m (Library.IntList.top xs) a ∧ a.block ≤ j ∧ j ≤ a.block + 2

Theseus.Library.IntList.Ready.freed_reachable {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {phase : Phase} {a : Addr} (h : Library.IntList.Ready m s xs phase)
  (reach : Library.IntList.reaches m (Library.IntList.top xs) a) :
  (Library.IntList.cleared m s xs).blocks[a.block]? = some none

Theseus.Library.IntList.cleared.same {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {j : Nat}
  (lt : j < m.blocks.size) (ne : s.field.block ≠ j) (outside : ¬Library.IntList.inside xs j) :
  (Library.IntList.cleared m s xs).blocks[j]? = m.blocks[j]?

Theseus.Library.IntList.cleared.retired {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {j : Nat} (lo : m.blocks.size ≤ j) (hi : j < (Library.IntList.cleared m s xs).blocks.size) :
  (Library.IntList.cleared m s xs).blocks[j]? = some none

Theseus.Library.IntList.Ready.popped {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} (h : Library.IntList.Ready m s (n :: xs)) :
  Library.IntList.Ready (Library.IntList.popped m s n xs) s xs

Theseus.Library.IntList.Ready.pop_freed {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} {j : Nat} (h : Library.IntList.Ready m s (n :: xs)) (own : n.owns j) :
  (Library.IntList.popped m s n xs).blocks[j]? = some none

Theseus.Library.IntList.popped.same {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} {j : Nat} (lt : j < m.blocks.size) (ne : s.field.block ≠ j) (outside : ¬n.owns j) :
  (Library.IntList.popped m s n xs).blocks[j]? = m.blocks[j]?

Theseus.Library.IntList.popped.retired {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} {j : Nat} (lo : m.blocks.size ≤ j)
  (hi : j < (Library.IntList.popped m s n xs).blocks.size) : (Library.IntList.popped m s n xs).blocks[j]? = some none

Theseus.Library.IntList.pop_success {m : Memory} {s : Library.IntList.Site} {n : Library.IntList.Node}
  {xs : List Library.IntList.Node} {a : Addr} {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  {g : Nat} {b : Block} {v : Value} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s (n :: xs)) (guard : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc a], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 2 ≤ 2 ^ 31)
  (slot : Logic.Indexed.Slot m a b g Ty.int Phase.live v) (away : ¬Library.IntList.footprint s (n :: xs) a.block) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.popName order :: k) stack m)
    (State.live k (boolean true :: vs) (Library.IntList.popped (Logic.Indexed.put m a b (Value.num n.value)) s n xs))
```

## Unsigned size operations and upstream calls

```lean
Theseus.Logic.arithmetic_ulong {n : Nat} (h : n < 2 ^ 64) : arithmetic Ty.ulong ↑n = Except.ok (Value.num ↑n)

Theseus.Logic.size_add {m : Memory} {n d : Nat} (bound : n + d < 2 ^ 64) :
  binaryOp m Ty.ulong "+" (Value.num ↑n) (Value.num ↑d) = Except.ok (m, Value.num ↑(n + d))

Theseus.Logic.size_sub {m : Memory} {n d : Nat} (ge : d ≤ n) (bound : n < 2 ^ 64) :
  binaryOp m Ty.ulong "-" (Value.num ↑n) (Value.num ↑d) = Except.ok (m, Value.num ↑(n - d))

Theseus.Logic.size_mod {m : Memory} {n d : Nat} (pos : 0 < d) :
  binaryOp m Ty.ulong "%" (Value.num ↑n) (Value.num ↑d) = Except.ok (m, Value.num ↑(n % d))

Theseus.Logic.Eval.size_inc {i : Info} {p : Program} {m mid : Memory} {a : Addr} {b : Block} {g n : Nat} {e : Expr}
  (arg : Logic.Eval p e m (Value.loc a) mid) (ty : i.ty = Ty.ulong)
  (slot : Logic.Indexed.Slot mid a b g Ty.ulong Phase.live (Value.num ↑n)) (bound : n + 1 < 2 ^ 64) :
  Logic.Eval p (Expr.unary i "++" false e) m (Value.loc a) (Logic.Indexed.put mid a b (Value.num ↑(n + 1)))

Theseus.Logic.Eval.size_dec {i : Info} {p : Program} {m mid : Memory} {a : Addr} {b : Block} {g n : Nat} {e : Expr}
  (arg : Logic.Eval p e m (Value.loc a) mid) (ty : i.ty = Ty.ulong)
  (slot : Logic.Indexed.Slot mid a b g Ty.ulong Phase.live (Value.num ↑n)) (pos : 0 < n) (bound : n < 2 ^ 64) :
  Logic.Eval p (Expr.unary i "--" false e) m (Value.loc a) (Logic.Indexed.put mid a b (Value.num ↑(n - 1)))

Theseus.Logic.size_wrap (m : Memory) :
  binaryOp m Ty.ulong "+" (Value.num (2 ^ 64 - 1)) (Value.num 1) = Except.ok (m, Value.num 0)

Theseus.Logic.size_mod_zero (m : Memory) (x : Nat) :
  binaryOp m Ty.ulong "%" (Value.num ↑x) (Value.num 0) = Except.error (Fault.ub "division or remainder by zero")

Theseus.Library.Ring.increment_back {p : Program} {m : Memory} {a d : Addr} {b c : Block} {i : Info} {order : List Nat}
  {stack vs : Stack} {k : Code} {g count cap : Nat} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.ringName)
  (field : ∃ f, List.find? (fun x => x.id == Library.Ring.sizeId) b.fields = some f ∧ f.binding = some d)
  (slot : Logic.Indexed.Slot m d c g Ty.ulong Phase.live (Value.num ↑count)) (available : count < cap)
  (limit : cap < 2 ^ 64) (hd : gather order stack = ([Value.ptr a], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Ring.incrementBackName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.Method.padded (Logic.Indexed.put m d c (Value.num ↑(count + 1))) 1))

Theseus.Library.Ring.Counts.increment_back_spec {s : Library.Ring.Counts} {n cap : Nat} {p : Program}
  (link : Header.Linked Library.Ring.library p) (available : n < cap) (limit : cap < 2 ^ 64)
  (X : Iris.GName → Logic.Assertion) :
  Logic.Indexed.Method p Library.Ring.incrementBackName s.view [] (n, cap) (n + 1, cap) Value.unit 1
    (fun j => j = s.used.block) X X

Theseus.Library.Ring.front_ref {p : Program} {m : Memory} {a base : Addr} {b c : Block} {g head n : Nat} {x : Int}
  (link : Header.Linked Library.Ring.library p) (h : Library.Ring.Receiver m a b Library.Ring.ringName)
  (data : Library.Ring.Data m b base) (index : Library.Ring.Word m b Library.Ring.headId head)
  (range : Logic.Indexed.Range m base n) (bound : head < n)
  (cell : Logic.Indexed.Slot m (Logic.Indexed.advance base head) c g Ty.int Phase.live (Value.num x)) :
  Library.Ring.Observation p m a Library.Ring.frontRefName (Value.loc (Logic.Indexed.advance base head))

Theseus.Library.Ring.default_pop {p : Program} {m : Memory} {a d : Addr} {b c : Block} {g : Nat} {x : Int} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.popperName)
  (cell : Logic.Indexed.Slot m d c g Ty.int Phase.live (Value.num x))
  (hd : gather order stack = ([Value.ptr a, Value.loc d], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Ring.popperCallName order :: k) stack m)
    (State.live k (Value.num x :: vs) (Library.Method.padded m 1))
```

## Ordinary prefixes, call observations and record lifetimes

```lean
Theseus.Logic.VerifiedMain.normal {p : Program} {answer : Int}
  (checked : Logic.VerifiedMain p (fun x => x = answer) fun x => False) : Logic.NormalResult p answer

Theseus.Logic.Segment.lead {p : Program} {t u : State} {w : Logic.Word} {k : Code} {vs : Stack} {m : Memory}
  (step : CoreLife.outgoing p (State.live k vs m) = [u]) (silent : RollbackTrace.observe (State.live k vs m) u = [])
  (tail : Logic.Segment p u t w) : Logic.Segment p (State.live k vs m) t w

Theseus.Logic.Segment.follow {p : Program} {s t u : State} {w : Logic.Word} (head : Logic.Segment p s u w)
  (tail : Logic.To p u t) : Logic.Segment p s t w

Theseus.Logic.Segment.emit {p : Program} {t u : State} {w : Logic.Word} {k : Code} {vs : Stack} {m : Memory}
  (step : CoreLife.outgoing p (State.live k vs m) = [u]) (seen : RollbackTrace.observe (State.live k vs m) u = w)
  (tail : Logic.To p u t) : Logic.Segment p (State.live k vs m) t w

Theseus.Logic.EvalWord.constructOne {p : Program} {w : Logic.Word} {k code : Code} {vs stack : Stack}
  {m mid out : Memory} {e : Expr} {v : Value} {i : Info} {ctor : String} (arg : Logic.EvalWord p e m v mid w)
  (launch : launchCtor p i ctor [0] k (v :: vs) mid false = State.live code stack out) :
  Logic.Segment p (State.live (Instr.eval (Expr.construct i ctor [e]) :: k) vs m) (State.live code stack out) w

Theseus.Logic.Arguments.call3_last {p : Program} {t : State} {w : Logic.Word} {k : Code} {vs : Stack} {m out : Memory}
  {i : Info} {x y z : Value} {a b c : Expr} {fn : String} (first : Logic.Eval p a m x m) (second : Logic.Eval p b m y m)
  (first' : Logic.Eval p a out x out) (second' : Logic.Eval p b out y out)
  (third :
    ∀ {k : Code} {vs : List Value},
      Logic.ArgumentSite k → Logic.Segment p (State.live (Instr.eval c :: k) vs m) (State.live k (z :: vs) out) w)
  (call :
    ∀ (order : List Nat) (stack : Stack),
      gather order stack = ([x, y, z], vs) → Logic.To p (State.live (Instr.invoke i fn order :: k) stack out) t) :
  Logic.Segment p (State.live (Instr.eval (Expr.call i fn [a, b, c]) :: k) vs m) t w

Theseus.Logic.Indexed.Invocation.observed {p : Program} {γ : Iris.GName} {name : String} {args : Stack} {m : Memory}
  {P : Logic.Assertion} {ready : Prop} {k : Code} {vs : Stack} {count : Nat} {word : Logic.Word} {value : Value}
  (runtime : m.constantFloor = none) (read : Logic.Indexed.heap γ m ∗ P ⊢ ⌜ready⌝)
  (run :
    ∀ (i : Info) (order : List Nat) (stack : Stack),
      ready →
        gather order stack = (args, vs) →
          Logic.Segment p (State.live (Instr.invoke i name order :: k) stack m)
            (State.live k (value :: vs) { blocks := Logic.Object.holes m.blocks count, scopes := m.scopes }) word) :
  Logic.Indexed.Invocation γ p name args m P k vs (Logic.Indexed.retained m count value word P)

Theseus.Library.RecordLocal.beginCtor {p : Program} {m mid : Memory} {id cls ctor : String} {i : Info} {k : Code}
  {vs : Stack} {a : Addr} {args : List Expr}
  (reserve : m.reserveLocal (Library.RecordLocal.binding id cls) = Except.ok (mid, a)) :
  Logic.To p
    (State.live
      (Instr.exec (Stmt.seq [Stmt.decl (Library.RecordLocal.binding id cls) (Expr.construct i ctor args)]) :: k) vs m)
    (State.live
      (Instr.eval (Expr.construct i ctor args) :: Instr.initLocal i (Library.RecordLocal.binding id cls) a :: k) vs mid)

Theseus.Library.RecordLocal.noArgs {p : Program} {m : Memory} {ctor : String} {i : Info} {k : Code} {vs : Stack}
  (ordinary : ctorCode i ctor [] = [Instr.construct i ctor []]) :
  Logic.To p (State.live (Instr.eval (Expr.construct i ctor []) :: k) vs m)
    (State.live (Instr.construct i ctor [] :: k) vs m)

Theseus.Library.RecordLocal.finish {p : Program} {m : Memory} {id cls : String} {i : Info} {k : Code} {vs : Stack}
  {a : Addr} (live : m.phaseAt a.block = some Phase.live) :
  Logic.To p (State.live (Instr.initLocal i (Library.RecordLocal.binding id cls) a :: k) (Value.loc a :: vs) m)
    (State.live k vs m)

Theseus.Library.OneField.enter {p : Program} {m : Memory} {s : Library.OneField.Site} {k : Code} {vs : Stack}
  {name : String} {body : Stmt}
  (defn :
    List.find? (fun x => x.name == name) p.funcs =
      some
        { name := name, params := [{ id := "this", ty := (Ty.record s.cls).ptr }], result := Ty.void, body := body,
          nonThrowing := true })
  (named : name.isEmpty = false) (nz : s.root ≠ 0) (header : m.blocks[s.root]? = some (some (s.header Phase.live)))
  (runtime : m.constantFloor = none) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy name (Value.loc s.loc) :: k) vs m)
    (State.live (Instr.exec body :: Instr.endCall name Ty.void :: Instr.barrier :: Library.OneField.tail s k) vs
      (Library.Method.frame s.cls s.loc Library.Method.Arg.none (Library.OneField.ending m s)))
    [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := name }]

Theseus.Library.OneField.destroy_member {p : Program} {m : Memory} {a : Addr} {k : Code} {vs : Stack} {t : Ty}
  {v : Value} {offset root : Nat} (nz : a.block ≠ 0)
  (present : m.blocks[a.block]? = some (some (Library.OneField.member root offset t v)))
  (scalar : Memory.scalarElement t = true) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc a) :: k) vs m)
    (State.live k vs
      (Library.OneField.replace m a.block (Library.OneField.ended (Library.OneField.member root offset t v))))

Theseus.Library.OneField.teardown {p : Program} {m : Memory} {s : Library.OneField.Site} {k : Code} {vs : Stack}
  {t : Ty} {v : Value} (before : s.root < s.member)
  (header : m.blocks[s.root]? = some (some (s.header Phase.destroying)))
  (field : m.blocks[s.member]? = some (some (Library.OneField.member s.root 0 t v)))
  (scalar : Memory.scalarElement t = true) :
  Logic.To p (State.live (Instr.destroyMembers (Value.loc s.loc) :: k) vs m)
    (State.live k vs (Library.OneField.retired m s t v))
```

## Construction and transfer at declarations

```lean
Theseus.Library.Unique.Fresh.complete {p : Program} {f : Library.Unique.Fresh} {m : Memory} {arg : Library.Method.Arg}
  {n : Nat} {i : Info} {k : Code} {vs : Stack} {q : Library.Unique.Point} {fn : String} (h : Library.Unique.Pending f m)
  (notMain : fn ≠ "main") (target : Library.Unique.Target m q) (cost : n = 0 ∨ arg.cost = 1) :
  Logic.To p
    (State.live (f.fieldTail i fn k) vs
      (Library.Method.padded (Library.Method.frame Library.Unique.cls f.loc arg (f.initialized m q)) n))
    (State.live k vs (f.published m q (n + arg.cost)))

Theseus.Library.Unique.Fresh.prepare {p : Program} {m : Memory} {k : Code} {vs : Stack} {e : Expr}
  (simple :
    ∀ (k : Code) (vs : Stack),
      evalField none Library.Unique.Source.data e k vs m =
        State.live (Instr.eval e :: Instr.initField e.info none Library.Unique.Source.data :: k) vs m) :
  Logic.To p (State.live (Instr.exec (Stmt.fieldInit Library.Unique.Source.data e) :: k) vs m)
    (State.live (Instr.eval e :: Instr.initField e.info none Library.Unique.Source.data :: k) vs m)

Theseus.Library.Unique.empty {p : Program} {f : Library.Unique.Fresh} {m : Memory} {i : Info} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Pending f m) (type : i.ty = Library.Unique.ty)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (f.emptyTail i k) vs m) (State.live k vs out) ∧
      (Library.Unique.Created f m out 2 fun x => False) ∧ Library.Unique.Ready out (f.site m) none

Theseus.Library.Unique.adopt {p : Program} {f : Library.Unique.Fresh} {m : Memory} {i : Info} {k : Code} {vs : Stack}
  {q : Library.Unique.Point} (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Pending f m)
  (type : i.ty = Library.Unique.ty) (target : Library.Unique.Target m q) (room : m.blocks.size + 3 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (f.tail i Library.Unique.adoptName k) (Library.Unique.ptr q :: vs) m) (State.live k vs out) ∧
      (Library.Unique.Created f m out 3 fun x => False) ∧ Library.Unique.Ready out (f.site m) q

Theseus.Library.Unique.Fresh.staged {f : Library.Unique.Fresh} {m : Memory} {d : Library.Unique.Site}
  {q : Library.Unique.Point} (h : Library.Unique.Pending f m) (src : Library.Unique.Ready m d q)
  (prior : d.member < f.bs.size) : Library.Unique.Ready (f.started m) d q

Theseus.Library.Unique.Fresh.initializeMove {p : Program} {f : Library.Unique.Fresh} {m : Memory}
  {d : Library.Unique.Site} {q : Library.Unique.Point} {i : Info} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Unique.library p) (h : Library.Unique.Pending f m) (src : Library.Unique.Ready m d q)
  (prior : d.member < f.bs.size) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 4 ≤ 2 ^ 31) :
  have e := Library.Unique.Source.releaseAt "10:47" "d2";
  Logic.To p
    (State.live (Instr.exec (Stmt.fieldInit Library.Unique.Source.data e) :: f.fieldTail i Library.Unique.moveName k) vs
      (f.moveFrame m d))
    (State.live (Instr.initField e.info none Library.Unique.Source.data :: f.fieldTail i Library.Unique.moveName k)
      (Library.Unique.ptr q :: vs) (f.localFrame (Library.Unique.set m d q none) (Library.Unique.Fresh.moveArg d) 2))

Theseus.Library.Unique.move {p : Program} {f : Library.Unique.Fresh} {m : Memory} {d : Library.Unique.Site}
  {q : Library.Unique.Point} {i : Info} {k : Code} {vs : Stack} (link : Header.Linked Library.Unique.library p)
  (h : Library.Unique.Pending f m) (type : i.ty = Library.Unique.ty) (src : Library.Unique.Ready m d q)
  (prior : d.member < f.bs.size) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 4 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (f.tail i Library.Unique.moveName k) (Value.loc d.loc :: vs) m) (State.live k vs out) ∧
      (Library.Unique.Created f m out 4 fun x => x = d.member) ∧
        Library.Unique.Ready out (f.site m) q ∧ Library.Unique.Ready out d none

Theseus.Library.Unique.empty_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Empty p Library.Unique.concrete

Theseus.Library.Unique.adopt_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Adopt p Library.Unique.concrete

Theseus.Library.Unique.move_spec {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Move p Library.Unique.concrete

Theseus.Library.Unique.implementation {p : Program} (link : Header.Linked Library.Unique.library p) :
  Library.Unique.Spec p Library.Unique.concrete

Theseus.Library.Unique.View.reserve {f : Library.Unique.Fresh} {d : Library.Unique.Site} {h : Library.Unique.Holding}
  (V : Library.Unique.View) (valid : V.valid f.before d h) : V.valid f.destination d h

Theseus.Library.Unique.Empty.declare {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {f : Library.Unique.Fresh}
  {k : Code} {vs : Stack} {i : Info} (call : Library.Unique.Empty p V) (type : i.ty = Library.Unique.ty)
  (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (room : f.bs.size + 3 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Instr.exec (f.stmt i Library.Unique.emptyName []) :: k) vs f.before) f.before
    iprop(emp) k vs (Library.Unique.created V γ f f.destination 2 none)

Theseus.Library.Unique.Adopt.fresh {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {f : Library.Unique.Fresh}
  {k : Code} {vs : Stack} {o i : Info} {x : Int} {e : Expr} (call : Library.Unique.Adopt p V)
  (type : i.ty = Library.Unique.ty) (scalar : o.ty = Ty.int.ptr)
  (arg : Logic.Eval p e f.destination (Value.num x) f.destination) (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) (room : f.bs.size + 5 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live (Instr.exec (f.stmt i Library.Unique.adoptName [Expr.newObj o none (some e)]) :: k) vs f.before)
    f.before iprop(emp) k vs
    (Library.Unique.created V γ f (Library.Unique.initialized f x) 3 (Library.Unique.initialValue f x))

Theseus.Library.Unique.Move.declare {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {f : Library.Unique.Fresh}
  {k : Code} {vs : Stack} {i : Info} {e : Expr} {d : Library.Unique.Site} {h : Library.Unique.Holding}
  (call : Library.Unique.Move p V) (type : i.ty = Library.Unique.ty)
  (arg : Logic.Eval p e f.destination (Value.loc d.loc) f.destination) (valid : V.valid f.before d h)
  (rt : f.before.constantFloor = none) (ordinary : Logic.Object.Ordinary k) (room : f.bs.size + 5 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Instr.exec (f.stmt i Library.Unique.moveName [e]) :: k) vs f.before) f.before
    (V.own γ d h) k vs fun e out ev =>
    iprop(⌜e = Logic.Exit.fall ∧
            ev = [] ∧
              (Library.Unique.Created f f.destination out 4 fun x => x = d.member) ∧
                V.valid out (f.site f.destination) h ∧ V.valid out d none⌝ ∗
        V.own γ (f.site f.destination) h ∗ V.own γ d none)

Theseus.Library.Unique.Spec.readopt {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {f : Library.Unique.Fresh}
  {k : Code} {vs : Stack} {o i : Info} {e : Expr} {d : Library.Unique.Site} {h : Library.Unique.Holding}
  (spec : Library.Unique.Spec p V) (type : i.ty = Library.Unique.ty)
  (self : Logic.Eval p e f.destination (Value.ptr d.loc) f.destination) (valid : V.valid f.before d h)
  (rt : f.before.constantFloor = none) (ordinary : Logic.Object.Ordinary k) (room : f.bs.size + 6 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live (Instr.exec (f.stmt i Library.Unique.adoptName [Expr.call o Library.Unique.releaseName [e]]) :: k) vs
      f.before)
    f.before (V.own γ d h) k vs (Library.Unique.transferred V γ f d h)
```

## Client scopes, borrowing and return

```lean
Theseus.Library.Unique.Caller.read_get {p : Program} {V : Library.Unique.View} {m : Memory} {s : Library.Unique.Site}
  {k : Code} {vs : Stack} {pos call : String} {γ : Iris.GName} {x : Int} {j : Nat} (get : Library.Unique.Get p V)
  (valid : V.valid m s (some (j, x))) (bound : m.lookup s.id = Except.ok (Value.loc s.loc))
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Library.Unique.Caller.read pos call s.id) :: k) vs m) m
    (V.own γ s (some (j, x))) k vs
    (Library.Unique.Caller.sameRead V γ m s (some (j, x)) (Logic.Exit.value (Value.num x)))

Theseus.Library.Unique.Caller.check_get {p : Program} {V : Library.Unique.View} {m : Memory} {s : Library.Unique.Site}
  {k : Code} {vs : Stack} {pos value : String} {γ : Iris.GName} {reject : Stmt} (get : Library.Unique.Get p V)
  (live : V.live m s) (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (guarded : m.blocks[0]? = some none) :
  Logic.Indexed.Rule γ p
    (State.live
      (Instr.exec
          (Stmt.branch
            (Expr.binary (Library.Unique.Caller.info Ty.bool pos) "!=" (Library.Unique.Caller.observe pos s.id)
              (Library.Unique.Caller.null value))
            reject Stmt.skip) ::
        k)
      vs m)
    m (V.own γ s none) k vs (Library.Unique.Caller.sameRead V γ m s none Logic.Exit.fall)

Theseus.Library.Unique.Caller.Context.post {V : Library.Unique.View} {rest : List Scope} {m out : Memory}
  {xs ys : List Library.Unique.Item} {cost : Nat} {q : Library.Unique.Point} {W : Nat → Prop}
  (c : Library.Unique.Caller.Context V rest m xs) (step : Library.Unique.Post m out cost W q)
  (flow : Library.Unique.Flow m out (Option.toList q)) (live : V.liveItems out ys)
  (names : Library.Unique.lexical xs = Library.Unique.lexical ys)
  (remain : ∀ (j : Nat), Library.Unique.owns xs j → q ≠ some j → Library.Unique.owns ys j) :
  Library.Unique.Caller.Context V rest out ys

Theseus.Library.Unique.Caller.Context.read {V : Library.Unique.View} {rest : List Scope} {m out : Memory}
  {xs : List Library.Unique.Item} {cost : Nat} (c : Library.Unique.Caller.Context V rest m xs)
  (step : Library.Unique.Post m out cost (fun x => False) none) : Library.Unique.Caller.Context V rest out xs

Theseus.Library.Unique.Caller.Context.created {V : Library.Unique.View} {mid out : Memory}
  {xs ys : List Library.Unique.Item} {cost : Nat} {W : Nat → Prop} {f : Library.Unique.Fresh}
  {h : Library.Unique.Holding} (c : Library.Unique.Caller.Context V f.rest f.before xs)
  (step : Library.Unique.Created f mid out cost W) (flow : Library.Unique.Flow f.before out [])
  (new : V.valid out (f.site mid) h) (tail : V.liveItems out ys)
  (names : Library.Unique.lexical xs = Library.Unique.lexical ys)
  (old : ∀ (j : Nat), Library.Unique.owns xs j → Library.Unique.owns ({ site := f.site mid, held := h } :: ys) j)
  (added :
    ∀ (j : Nat),
      f.bs.size ≤ j →
        j < mid.blocks.size →
          (∃ b, out.blocks[j]? = some (some b)) → Library.Unique.owns ({ site := f.site mid, held := h } :: ys) j) :
  Library.Unique.Caller.Context V f.rest out ({ site := f.site mid, held := h } :: ys)

Theseus.Library.Unique.Caller.Context.declared {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {f : Library.Unique.Fresh} {m out : Memory} {n : Nat} {h : Library.Unique.Holding}
  (c : Library.Unique.Caller.Context V f.rest f.before xs) (step : Library.Unique.Created f m out n fun x => False)
  (pending : Library.Unique.Pending f m) (prior : ∀ (j : Nat), j < f.bs.size → m.blocks[j]? = f.bs[j]?)
  (flow : Library.Unique.Flow f.before m []) (new : V.valid out (f.site m) h)
  (extra : ∀ (j : Nat), f.bs.size ≤ j → j < m.blocks.size → { site := f.site m, held := h }.owns j) :
  Library.Unique.Caller.Context V f.rest out ({ site := f.site m, held := h } :: xs)

Theseus.Library.Unique.Caller.Context.empty {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {f : Library.Unique.Fresh} {out : Memory} (c : Library.Unique.Caller.Context V f.rest f.before xs)
  (step : Library.Unique.Created f f.destination out 2 fun x => False) (new : V.valid out (f.site f.destination) none) :
  Library.Unique.Caller.Context V f.rest out ({ site := f.site f.destination, held := none } :: xs)

Theseus.Library.Unique.Caller.Context.make {V : Library.Unique.View} {xs : List Library.Unique.Item}
  {f : Library.Unique.Fresh} {out : Memory} {x : Int} (c : Library.Unique.Caller.Context V f.rest f.before xs)
  (step : Library.Unique.Created f (Library.Unique.initialized f x) out 3 fun x => False)
  (new : V.valid out (f.site (Library.Unique.initialized f x)) (Library.Unique.initialValue f x)) :
  Library.Unique.Caller.Context V f.rest out
    ({ site := f.site (Library.Unique.initialized f x), held := Library.Unique.initialValue f x } :: xs)

Theseus.Library.Unique.Caller.Context.move {V : Library.Unique.View} {f : Library.Unique.Fresh} {out : Memory}
  {h : Library.Unique.Holding} {d : Library.Unique.Site}
  (c : Library.Unique.Caller.Context V f.rest f.before [{ site := d, held := h }])
  (step : Library.Unique.Created f f.destination out 4 fun x => x = d.member)
  (new : V.valid out (f.site f.destination) h) (empty : V.valid out d none) :
  Library.Unique.Caller.Context V f.rest out [{ site := f.site f.destination, held := h }, { site := d, held := none }]

Theseus.Library.Unique.Caller.Complete.verified {p : Program} {x : Int} (run : Library.Unique.Caller.Complete p x) :
  Logic.VerifiedMain p (fun x_1 => x_1 = x) fun x => False

Theseus.Library.Unique.Caller.leave_return {p : Program} {V : Library.Unique.View} {m : Memory}
  {xs : List Library.Unique.Item} {γ : Iris.GName} {x : Int} {post : Logic.Post}
  (finish : Library.Unique.Caller.Finish p γ x post) (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V [{ }] m xs) (room : m.blocks.size + xs.length ≤ 2 ^ 31) :
  Logic.Indexed.heap γ m ∗ V.items γ xs ⊢
    Logic.wp p (State.live (Instr.jump Jump.ret :: Library.Unique.Caller.normal) [Value.num x] m) [] post

Theseus.Library.Unique.Caller.read_return {p : Program} {V : Library.Unique.View} {m : Memory}
  {xs : List Library.Unique.Item} {γ : Iris.GName} {x : Int} {j : Nat} {post : Logic.Post} {s : Library.Unique.Site}
  {pos call : String} (finish : Library.Unique.Caller.Finish p γ x post) (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V [{ }] m ({ site := s, held := some (j, x) } :: xs))
  (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (room : m.blocks.size + (xs.length + 2) ≤ 2 ^ 31) :
  Logic.Indexed.heap γ m ∗ V.items γ ({ site := s, held := some (j, x) } :: xs) ⊢
    Logic.wp p
      (State.live
        (Instr.exec (Stmt.ret (some (Library.Unique.Caller.read pos call s.id))) :: Library.Unique.Caller.normal) [] m)
      [] post

Theseus.Library.Unique.Caller.perm {γ : Iris.GName} {xs ys : List Library.Unique.Item} (V : Library.Unique.View)
  (pr : xs.Perm ys) : V.items γ xs ⊢ V.items γ ys

Theseus.Library.Unique.Caller.make {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code} {x : Int}
  {f : Library.Unique.Caller.File} {row col : Nat} {id : String} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m xs) (fits : Logic.Fits x) (room : m.blocks.size + 5 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (s : Library.Unique.Site) (j : Nat),
      s.id = id →
        Library.Unique.Caller.Context V rest out ({ site := s, held := some (j, x) } :: xs) →
          out.blocks.size = m.blocks.size + 5 →
            Library.Unique.Caller.Goal p V γ out ({ site := s, held := some (j, x) } :: xs) k post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (f.make row col id x) :: k) post

Theseus.Library.Unique.Caller.check {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs ys : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code} {x : Int}
  {s : Library.Unique.Site} {f : Library.Unique.Caller.File} {row col : Nat} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m xs) (bound : m.lookup s.id = Except.ok (Value.loc s.loc))
  (pr : xs.Perm ({ site := s, held := none } :: ys)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out xs →
        out.blocks.size = m.blocks.size + 1 → Library.Unique.Caller.Goal p V γ out xs k post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (f.check row col s.id x) :: k) post

Theseus.Library.Unique.Caller.move {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h : Library.Unique.Holding} {d : Library.Unique.Site}
  {f : Library.Unique.Caller.File} {row col : Nat} {id : String} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m [{ site := d, held := h }]) (distinct : d.id ≠ id)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 5 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (s : Library.Unique.Site),
      s.id = id →
        Library.Unique.Caller.Context V rest out [{ site := s, held := h }, { site := d, held := none }] →
          out.blocks.size = m.blocks.size + 5 →
            Library.Unique.Caller.Goal p V γ out [{ site := s, held := h }, { site := d, held := none }] k post) :
  Library.Unique.Caller.Goal p V γ m [{ site := d, held := h }] (Instr.exec (f.move row col id d.id) :: k) post

Theseus.Library.Unique.Caller.first {p : Program} {V : Library.Unique.View} {x : Int} {f : Library.Unique.Caller.File}
  (spec : Library.Unique.Spec p V) (entry : Library.Unique.Caller.EntryA p f x) (distinct : f.a ≠ f.b)
  (fits : Logic.Fits x) : Library.Unique.Caller.Complete p x

Theseus.Library.Unique.Client.first_owner {p : Program} {V : Library.Unique.View}
  (entry : Library.Unique.Caller.EntryA p Library.Unique.Client.firstFile 42) (spec : Library.Unique.Spec p V) :
  Library.Unique.Caller.Complete p 42

Theseus.Library.Unique.Client.callerA {p : Program} {V : Library.Unique.View}
  (entry : Library.Unique.Caller.EntryA p Library.Unique.Client.firstFile 42) (spec : Library.Unique.Spec p V) :
  Logic.VerifiedMain p (fun x => x = 42) fun x => False

Theseus.Library.Unique.entryA :
  Library.Unique.Caller.EntryA Library.Unique.programA (Library.Unique.Caller.source "examples/library/unique_a.cpp") 42

Theseus.Library.Unique.entryB :
  Library.Unique.Caller.EntryB Library.Unique.programB (Library.Unique.Caller.source "examples/library/unique_b.cpp") 10
    20 22

Theseus.Library.Unique.completeA : Library.Unique.Caller.Complete Library.Unique.programA 42

Theseus.Library.Unique.verifiedA : Logic.VerifiedMain Library.Unique.programA (fun x => x = 42) fun x => False

Theseus.Library.Unique.safeA : Logic.NormalResult Library.Unique.programA 42

Theseus.Library.Unique.onlyA {o : Outcome} (path : OutcomeOf Library.Unique.programA o) : o = Outcome.normal 42

Theseus.Library.Unique.exactA (o : Outcome) : OutcomeOf Library.Unique.programA o ↔ o = Outcome.normal 42

Theseus.Library.Unique.reject_owning_source :
  ¬Logic.VerifiedMain Library.Unique.programA (fun x => x = 1) fun x => False
```

## List reversal, accounting and construction

```lean
Theseus.Library.IntList.Turn.ready {m : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  (h : Library.IntList.Turn m s xs ys) : Library.IntList.Ready (Library.IntList.stitch m s xs ys) s (xs.reverse ++ ys)

Theseus.Library.IntList.Turn.writes {m : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  (h : Library.IntList.Turn m s xs ys) :
  Logic.Indexed.Changes m (Library.IntList.stitch m s xs ys) 0 (Library.IntList.footprint s (xs ++ ys))

Theseus.Library.IntList.Ready.reverse {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  (h : Library.IntList.Ready m s xs) : Library.IntList.Ready (Library.IntList.reversed m s xs) s xs.reverse

Theseus.Library.IntList.Ready.reverse_changes {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  (h : Library.IntList.Ready m s xs) :
  Logic.Indexed.Changes m (Library.IntList.reversed m s xs) (xs.length + 2) (Library.IntList.footprint s xs)

Theseus.Library.IntList.reverse_step {m : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  {holes : Nat} {p : Program} {n : Library.IntList.Node} (h : Library.IntList.Turn m s (n :: xs) ys)
  (space : m.blocks.size + 2 + holes < 2 ^ 31) :
  Logic.Stable.Exec p (Stmt.block Library.IntList.Source.revSteps) (Library.IntList.stage m s ys holes)
    (Library.IntList.stage (Library.IntList.flip m s n xs ys) s (n :: ys) (holes + 1))

Theseus.Library.IntList.reverse_loop {m : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  {holes : Nat} {p : Program} {k : Code} {vs : Stack} (h : Library.IntList.Turn m s xs ys)
  (g : Library.IntList.Guarded m) (space : m.blocks.size + 2 + holes + xs.length ≤ 2 ^ 31) :
  Logic.Stable p
    (State.live
      (Theseus.Library.IntList.test✝ ++
        Instr.exec
            (Library.IntList.Source.assign "35:5" (Library.IntList.Source.head "35:5")
              (Library.IntList.Source.readVar "35:12" "d8")) ::
          Instr.leave :: k)
      vs (Library.IntList.stage m s ys holes))
    (State.live k vs (Library.IntList.outer (Library.IntList.stitch m s xs ys) s (holes + xs.length + 1)))

Theseus.Library.IntList.reverse {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {p : Program}
  {i : Info} {order : List Nat} {k : Code} {stack vs : Stack} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m) (hd : gather order stack = ([Value.ptr s.loc], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 2 + xs.length ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.reverseName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.IntList.reversed m s xs))

Theseus.Library.IntList.Action.refinement (action : Library.IntList.Action) (m : Memory)
  (xs : List Library.IntList.Node) :
  Library.IntList.values (action.next m xs) = action.update (Library.IntList.values xs)

Theseus.Library.IntList.Effect.existing {m out : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {action : Library.IntList.Action} {j : Nat} {arr : Bool} (e : Library.IntList.Effect m out s xs action)
  (lt : j < m.blocks.size) :
  Library.IntList.DynamicAt out j arr ↔ Library.IntList.DynamicAt m j arr ∧ ¬action.reclaimed xs j

Theseus.Library.IntList.Effect.fresh {m out : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {action : Library.IntList.Action} {j : Nat} {arr : Bool} (V : Library.IntList.View)
  (e : Library.IntList.Effect m out s xs action) (after : V.live out s (action.next m xs)) (ge : m.blocks.size ≤ j) :
  Library.IntList.DynamicAt out j arr ↔ arr = false ∧ ∃ n, n ∈ action.next m xs ∧ n.root = j

Theseus.Library.IntList.Effect.no_orphans {m out : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {action : Library.IntList.Action} {j : Nat} {arr : Bool} (V : Library.IntList.View)
  (e : Library.IntList.Effect m out s xs action) (_before : V.live m s xs) (after : V.live out s (action.next m xs)) :
  Library.IntList.DynamicAt out j arr ∧ ¬Library.IntList.footprint s (action.next m xs) j ↔
    Library.IntList.DynamicAt m j arr ∧ ¬Library.IntList.footprint s xs j

Theseus.Library.IntList.History.refinement {m out : Memory} {s : Library.IntList.Site}
  {xs ys : List Library.IntList.Node} {V : Library.IntList.View} {actions : List Library.IntList.Action}
  (h : Library.IntList.History V s m xs actions out ys) :
  Library.IntList.values ys = List.foldl (fun zs a => a.update zs) (Library.IntList.values xs) actions

Theseus.Library.IntList.History.size {m out : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  {V : Library.IntList.View} {actions : List Library.IntList.Action}
  (h : Library.IntList.History V s m xs actions out ys) :
  out.blocks.size = m.blocks.size + Library.IntList.History.budget (Library.IntList.values xs) actions

Theseus.Library.IntList.History.no_orphans {m out : Memory} {s : Library.IntList.Site}
  {xs ys : List Library.IntList.Node} {j : Nat} {arr : Bool} {V : Library.IntList.View}
  {actions : List Library.IntList.Action} (h : Library.IntList.History V s m xs actions out ys) :
  Library.IntList.DynamicAt out j arr ∧ ¬Library.IntList.footprint s ys j ↔
    Library.IntList.DynamicAt m j arr ∧ ¬Library.IntList.footprint s xs j

Theseus.Library.IntList.History.teardown {m out : Memory} {s : Library.IntList.Site} {xs ys : List Library.IntList.Node}
  {j : Nat} {arr : Bool} {V : Library.IntList.View} {actions : List Library.IntList.Action} {final : Memory}
  (h : Library.IntList.History V s m xs actions out ys) (finish : Library.IntList.Destroyed s ys out final) :
  Library.IntList.DynamicAt final j arr ↔ Library.IntList.DynamicAt m j arr ∧ ¬Library.IntList.footprint s xs j

Theseus.Library.IntList.construct {f : Library.IntList.Fresh} {p : Program} {i : Info} {vs : Stack} {k : Code}
  (link : Header.Linked Library.IntList.library p) (runtime : f.before.constantFloor = none)
  (g : Library.IntList.Guarded f.before) (type : i.ty = Library.IntList.ty) (space : f.bs.size + 3 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.exec (f.stmt i) :: k) vs f.before) (State.live k vs out) ∧
      Library.IntList.Created f out ∧ Library.IntList.Guarded out ∧ Library.IntList.Ready out f.site []

Theseus.Library.IntList.Build.make {f : Library.IntList.Build} {p : Program}
  (link : Header.Linked Library.IntList.library p) (nz : f.node.root ≠ 0) (rt : f.mem.constantFloor = none)
  (space : f.node.root + 6 ≤ 2 ^ 31)
  (x : Logic.Eval p (Library.IntList.Source.readVar "17:28" "d5" Ty.int) f.mem.enter (Value.num f.value) f.mem.enter)
  (tail : Logic.Eval p (Library.IntList.Source.read "17:35") f.mem.enter (Value.ptr f.tail) f.mem.enter) :
  Logic.Eval p Library.IntList.Source.makeNode f.mem.enter (Value.ptr f.node.loc) f.allocated.enter

Theseus.Library.IntList.Build.launch {f : Library.IntList.Build} {p : Program}
  (link : Header.Linked Library.IntList.library p) (nz : f.node.root ≠ 0) (rt : f.mem.constantFloor = none)
  (space : f.node.root + 6 ≤ 2 ^ 31) (k : Code) (vs : Stack) (order : List Nat) (args : Stack)
  (hd : gather order args = ([Value.num f.value, Value.ptr f.tail], vs)) :
  launchCtor p (Library.IntList.Source.info "17:16" Library.IntList.nodeTy) Library.IntList.nodeCtorName order
      (Instr.heapObject (Library.IntList.Source.info "17:12") :: k) args f.mem.enter false =
    State.live (Instr.exec Library.IntList.Source.nodeCtor.body :: f.continuation k) vs (f.stage 0)

Theseus.Library.IntList.Build.init {f : Library.IntList.Build} {p : Program} (nz : f.node.root ≠ 0)
  (rt : f.mem.constantFloor = none) : Logic.Exec p Library.IntList.Source.nodeCtor.body (f.stage 0) (f.stage 2)

Theseus.Library.IntList.Build.transfer {f : Library.IntList.Build} (nz : f.node.root ≠ 0) :
  f.registered.toHeap (Value.loc f.node.loc) = Except.ok (f.allocated.enter, Value.ptr f.node.loc)
```

## Upstream tag lifetime and index normalization

```lean
Theseus.Library.Ring.Tag.construct {m : Memory} {p : Program} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Ring.library p) (nz : m.blocks.size ≠ 0) (space : m.blocks.size + 3 ≤ 2 ^ 31)
  (site : Logic.ArgumentSite k) :
  Logic.Segment p (State.live (Instr.eval Library.Ring.Tag.expression :: k) vs m.enter)
    (State.live k (Value.loc (Library.Ring.Tag.copy m) :: vs) (Library.Ring.Tag.ready m)) (Library.Ring.Tag.events m)

Theseus.Library.Ring.Tag.leave {m : Memory} {p : Program} {k : Code} {vs : Stack} (nz : m.blocks.size ≠ 0) :
  Logic.To p (State.live (Instr.leave :: k) vs (Library.Method.padded (Library.Ring.Tag.ready m) 2))
    (State.live k vs (Library.Method.padded m 5))

Theseus.Library.Ring.modulo {p : Program} {m : Memory} {a d : Addr} {b : Block} {n cap : Nat} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.ringName) (field : Library.Ring.Word m b Library.Ring.capacityId cap)
  (pos : 0 < cap) (tag : ∃ c, m.element d = Except.ok c)
  (hd : gather order stack = ([Value.ptr a, Value.num ↑n, Value.loc d], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Ring.moduloName order :: k) stack m)
    (State.live k (Value.num ↑(n % cap) :: vs) (Library.Method.padded m 2))

Theseus.Library.Ring.normalize_call {m : Memory} {p : Program} {a : Addr} {b : Block} {cap n : Nat} {vs : Stack}
  {k : Code} (link : Header.Linked Library.Ring.library p) (h : Library.Ring.Receiver m a b Library.Ring.ringName)
  (direct : b.arraySite = none) (field : Library.Ring.Word m b Library.Ring.capacityId cap) (pos : 0 < cap)
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 7 ≤ 2 ^ 31) :
  have mid := Library.Ring.normBody m a n;
  Logic.Segment p (State.live (Instr.eval Library.Ring.Source.normalize :: k) vs mid)
    (State.live k (Value.num ↑(n % cap) :: vs) (Library.Method.padded mid 5)) (Library.Ring.Tag.events mid)

Theseus.Library.Ring.normalize {m : Memory} {p : Program} {a : Addr} {b : Block} {cap n : Nat} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.ringName) (direct : b.arraySite = none)
  (field : Library.Ring.Word m b Library.Ring.capacityId cap) (pos : 0 < cap)
  (hd : gather order stack = ([Value.ptr a, Value.num ↑n], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 7 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.normalizeName order :: k) stack m)
    (State.live k (Value.num ↑(n % cap) :: vs) (Library.Method.padded m 7))
    (Library.Ring.Tag.events (Library.Ring.normBody m a n))

Theseus.Library.Ring.normalize_events {m : Memory} {a : Addr} {n : Nat} :
  Library.Ring.Tag.events (Library.Ring.normBody m a n) =
    [RollbackTrace.Event.adopted { addr := { block := m.blocks.size + 3 }, generation := 0, dtor := "" }]

Theseus.Library.Ring.Counts.normalize_spec {p : Program} {s : Library.Ring.Counts} {γ : Iris.GName} {k : Code}
  {vs : Stack} {m : Memory} {cap : Nat} (link : Header.Linked Library.Ring.library p) (live : s.live m) (pos : 0 < cap)
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 7 ≤ 2 ^ 31) (index : Nat) :
  Logic.Indexed.Invocation γ p Library.Ring.normalizeName [Value.ptr s.loc, Value.num ↑index] m (s.borrowLimit γ cap) k
    vs
    (Logic.Indexed.retained m 7 (Value.num ↑(index % cap))
      (Library.Ring.Tag.events (Library.Ring.normBody m s.loc index)) (s.borrowLimit γ cap))
```

## Assignment, reset and release into a new owner

```lean
Theseus.Library.Unique.Caller.discard {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs : List Library.Unique.Item} {post : Logic.Post} {k : Code} {Q : Logic.Ensures} {P : Logic.Assertion} {e : Expr}
  (call : Logic.Indexed.Rule γ p (State.live (Instr.eval e :: Instr.drop :: k) [] m) m P (Instr.drop :: k) [] Q)
  (pre : V.items γ xs ⊢ P)
  (next :
    ∀ (exit : Logic.Exit) (out : Memory) (word : Logic.Word),
      Logic.Indexed.heap γ out ∗ Q exit out word ⊢ Logic.wp p (Logic.resume (Instr.drop :: k) [] exit out) word post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (Stmt.eval e) :: k) post

Theseus.Library.Unique.Caller.dropped {p : Program} {out : Memory} {k : Code} {v : Value} :
  Logic.To p (State.live (Instr.drop :: k) [v] out) (State.live k [] out)

Theseus.Library.Unique.Caller.Context.assign {V : Library.Unique.View} {m out : Memory} {rest : List Scope}
  {h r : Library.Unique.Holding} {s d : Library.Unique.Site}
  (c : Library.Unique.Caller.Context V rest m [{ site := d, held := r }, { site := s, held := h }])
  (dst : V.valid out s r) (src : V.valid out d none)
  (step : Library.Unique.Post m out 5 (fun j => j = s.member ∨ j = d.member) (Library.Unique.targetOf h)) :
  Library.Unique.Caller.Context V rest out [{ site := d, held := none }, { site := s, held := r }]

Theseus.Library.Unique.Caller.assign {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h r : Library.Unique.Holding} {s d : Library.Unique.Site}
  {f : Library.Unique.Caller.File} {row : Nat} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m [{ site := d, held := r }, { site := s, held := h }]) (ne : s.id ≠ d.id)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 5 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out [{ site := d, held := none }, { site := s, held := r }] →
        out.blocks.size = m.blocks.size + 5 →
          Library.Unique.Caller.Goal p V γ out [{ site := d, held := none }, { site := s, held := r }] k post) :
  Library.Unique.Caller.Goal p V γ m [{ site := d, held := r }, { site := s, held := h }]
    (Instr.exec (f.assign row s.id d.id) :: k) post

Theseus.Library.Unique.Caller.self {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h r : Library.Unique.Holding} {s d : Library.Unique.Site}
  {f : Library.Unique.Caller.File} {row : Nat} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m [{ site := d, held := r }, { site := s, held := h }]) (ne : s.id ≠ d.id)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out [{ site := d, held := r }, { site := s, held := h }] →
        out.blocks.size = m.blocks.size + 1 →
          Library.Unique.Caller.Goal p V γ out [{ site := d, held := r }, { site := s, held := h }] k post) :
  Library.Unique.Caller.Goal p V γ m [{ site := d, held := r }, { site := s, held := h }]
    (Instr.exec (f.assign row s.id s.id) :: k) post

Theseus.Library.Unique.Caller.live_perm {V : Library.Unique.View} {m : Memory} {xs ys : List Library.Unique.Item}
  (a : V.liveItems m xs) (pr : xs.Perm ys) : V.liveItems m ys

Theseus.Library.Unique.Caller.owns_perm {xs ys : List Library.Unique.Item} {j : Nat} (a : Library.Unique.owns xs j)
  (pr : xs.Perm ys) : Library.Unique.owns ys j

Theseus.Library.Unique.Caller.Context.replace {V : Library.Unique.View} {m mid out : Memory} {rest : List Scope}
  {xs ys zs : List Library.Unique.Item} {s : Library.Unique.Site} {h r : Library.Unique.Holding}
  (c : Library.Unique.Caller.Context V rest m xs) (before : xs.Perm ({ site := s, held := h } :: zs))
  (after : ys.Perm ({ site := s, held := r } :: zs)) (names : Library.Unique.lexical xs = Library.Unique.lexical ys)
  (away : ∀ (b : Library.Unique.Item), b ∈ zs → { site := s, held := h }.Away b) (sc : mid.scopes = m.scopes)
  (size : m.blocks.size ≤ mid.blocks.size) (old : ∀ (j : Nat), j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
  (added : ∀ (j : Nat), m.blocks.size ≤ j → j < mid.blocks.size → Library.Unique.targetOf r = some j)
  (step : Library.Unique.Post mid out 2 (fun x => x = s.member) (Library.Unique.targetOf h)) (live : V.valid out s r) :
  Library.Unique.Caller.Context V rest out ys

Theseus.Library.Unique.Caller.focus {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs zs : List Library.Unique.Item} {post : Logic.Post} {k : Code} {h : Library.Unique.Holding}
  {s : Library.Unique.Site} (before : xs.Perm ({ site := s, held := h } :: zs))
  (go :
    (∀ (b : Library.Unique.Item), b ∈ zs → { site := s, held := h }.Away b) →
      Library.Unique.Caller.Goal p V γ m xs k post) :
  Library.Unique.Caller.Goal p V γ m xs k post

Theseus.Library.Unique.Caller.reset_rule {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m mid : Memory}
  {xs ys zs : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code}
  {h r : Library.Unique.Holding} {e : Expr} {s : Library.Unique.Site} (c : Library.Unique.Caller.Context V rest m xs)
  (before : xs.Perm ({ site := s, held := h } :: zs)) (after : ys.Perm ({ site := s, held := r } :: zs))
  (names : Library.Unique.lexical xs = Library.Unique.lexical ys) (sc : mid.scopes = m.scopes)
  (size : m.blocks.size ≤ mid.blocks.size) (old : ∀ (j : Nat), j < m.blocks.size → mid.blocks[j]? = m.blocks[j]?)
  (added : ∀ (j : Nat), m.blocks.size ≤ j → j < mid.blocks.size → Library.Unique.targetOf r = some j)
  (call :
    Logic.Indexed.Rule γ p (State.live (Instr.eval e :: Instr.drop :: k) [] m) m (V.own γ s h) (Instr.drop :: k) []
      (Library.Unique.replaced V γ mid s h r))
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out ys →
        out.blocks.size = mid.blocks.size + 2 → Library.Unique.Caller.Goal p V γ out ys k post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (Stmt.eval e) :: k) post

Theseus.Library.Unique.Caller.fresh {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs ys zs : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code} {h : Library.Unique.Holding}
  {s : Library.Unique.Site} {f : Library.Unique.Caller.File} {row : Nat} {x : Int} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m xs) (before : xs.Perm ({ site := s, held := h } :: zs))
  (after : ys.Perm ({ site := s, held := some (m.blocks.size, x) } :: zs))
  (names : Library.Unique.lexical xs = Library.Unique.lexical ys) (bound : m.lookup s.id = Except.ok (Value.loc s.loc))
  (ordinary : Logic.Object.Ordinary k) (fits : Logic.Fits x) (room : m.blocks.size + 3 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out ys →
        out.blocks.size = m.blocks.size + 3 → Library.Unique.Caller.Goal p V γ out ys k post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (f.reset row s.id (some x)) :: k) post

Theseus.Library.Unique.Caller.clear {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs ys zs : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code} {h : Library.Unique.Holding}
  {s : Library.Unique.Site} {f : Library.Unique.Caller.File} {row : Nat} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m xs) (before : xs.Perm ({ site := s, held := h } :: zs))
  (after : ys.Perm ({ site := s, held := none } :: zs)) (names : Library.Unique.lexical xs = Library.Unique.lexical ys)
  (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Unique.Caller.Context V rest out ys →
        out.blocks.size = m.blocks.size + 2 → Library.Unique.Caller.Goal p V γ out ys k post) :
  Library.Unique.Caller.Goal p V γ m xs (Instr.exec (f.reset row s.id none) :: k) post

Theseus.Library.Unique.Caller.empty {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs : List Library.Unique.Item} {rest : List Scope} {post : Logic.Post} {k : Code} {pos id : String}
  (spec : Library.Unique.Spec p V) (c : Library.Unique.Caller.Context V rest m xs) (room : m.blocks.size + 3 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (s : Library.Unique.Site),
      s.id = id →
        Library.Unique.Caller.Context V rest out ({ site := s, held := none } :: xs) →
          out.blocks.size = m.blocks.size + 3 →
            Library.Unique.Caller.Goal p V γ out ({ site := s, held := none } :: xs) k post) :
  Library.Unique.Caller.Goal p V γ m xs
    (Instr.exec (Library.Unique.Caller.decl id pos Library.Unique.emptyName []) :: k) post

Theseus.Library.Unique.Caller.Context.take {V : Library.Unique.View} {mid out : Memory} {h : Library.Unique.Holding}
  {dest : Library.Unique.Fresh} {s d : Library.Unique.Site}
  (c : Library.Unique.Caller.Context V dest.rest dest.before [{ site := s, held := none }, { site := d, held := h }])
  (away : { site := s, held := none }.Away { site := d, held := h })
  (step : Library.Unique.Post dest.destination mid 2 (fun x => x = d.member) none)
  (create : Library.Unique.Created dest mid out 3 fun x => False) (new : V.valid out (dest.site mid) h)
  (empty : V.valid out d none) :
  Library.Unique.Caller.Context V dest.rest out
    [{ site := dest.site mid, held := h }, { site := s, held := none }, { site := d, held := none }]

Theseus.Library.Unique.Caller.take {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {rest : List Scope} {post : Logic.Post} {k : Code} {h : Library.Unique.Holding} {s d : Library.Unique.Site}
  {f : Library.Unique.Caller.File} {row : Nat} {id : String} (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V rest m [{ site := s, held := none }, { site := d, held := h }])
  (ne : d.id ≠ s.id) (distinct : d.id ≠ id) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 6 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (b : Library.Unique.Site),
      b.id = id →
        Library.Unique.Caller.Context V rest out
            [{ site := b, held := h }, { site := s, held := none }, { site := d, held := none }] →
          out.blocks.size = m.blocks.size + 6 →
            Library.Unique.Caller.Goal p V γ out
              [{ site := b, held := h }, { site := s, held := none }, { site := d, held := none }] k post) :
  Library.Unique.Caller.Goal p V γ m [{ site := s, held := none }, { site := d, held := h }]
    (Instr.exec (f.take row id d.id) :: k) post
```

## List ownership and arbitrary call streams

```lean
Theseus.Library.IntList.Destructor.run {p : Program} {m : Memory} {s : Library.IntList.Site}
  {xs : List Library.IntList.Node} {k : Code} {vs : Stack} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m) (space : m.blocks.size + 2 + xs.length ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy Library.IntList.dtorName (Value.loc s.loc) :: k) vs m)
    (State.live (Instr.destroyMembers (Value.loc s.loc) :: Instr.barrier :: k) vs
      (Library.IntList.Destructor.after m s xs))
    [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := Library.IntList.dtorName }]

Theseus.Library.IntList.destroy {p : Program} {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {k : Code} {vs : Stack} (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs)
  (g : Library.IntList.Guarded m) (space : m.blocks.size + 2 + xs.length ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.destroy Library.IntList.dtorName (Value.loc s.loc) :: k) vs m)
        (State.live k vs out)
        [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := Library.IntList.dtorName }] ∧
      Library.IntList.Destroyed s xs m out ∧ Library.IntList.Guarded out

Theseus.Library.IntList.Destroyed.reclaimed_iff {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {out : Memory} (post : Library.IntList.Destroyed s xs m out) (h : Library.IntList.Ready m s xs) (j : Nat) :
  (∃ b, m.blocks[j]? = some (some b)) ∧ out.blocks[j]? = some none ↔
    s.owns j ∨ ∃ a, Library.IntList.reaches m (Library.IntList.top xs) a ∧ a.block ≤ j ∧ j ≤ a.block + 2

Theseus.Library.IntList.allocate_node {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {x : Int}
  {p : Program} (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs)
  (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Eval p Library.IntList.Source.makeNode (Library.IntList.build m s xs x).mem.enter
    (Value.ptr (Library.IntList.newNode m x).loc) (Library.IntList.build m s xs x).allocated.enter

Theseus.Library.IntList.push_body {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {x : Int}
  {p : Program} {k : Code} {vs : Stack} (link : Header.Linked Library.IntList.library p)
  (h : Library.IntList.Ready m s xs) (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.To p
    (State.live (List.map Instr.exec Library.IntList.Source.pushBody ++ k) vs
      (Library.IntList.localMem s (Library.IntList.pushArg x) m))
    (State.live k vs
      (Library.IntList.prepend (Library.IntList.build m s xs x).allocated s xs (Library.IntList.newNode m x)))

Theseus.Library.IntList.push {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {x : Int}
  {p : Program} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num x], vs))
  (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc) (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.IntList.pushName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.IntList.pushed m s xs x))

Theseus.Library.IntList.Ready.pushed {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node} {x : Int}
  (h : Library.IntList.Ready m s xs) :
  Library.IntList.Ready (Library.IntList.pushed m s xs x) s (Library.IntList.newNode m x :: xs)

Theseus.Library.IntList.Ready.push_effect {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {x : Int} (h : Library.IntList.Ready m s xs) :
  Library.IntList.Effect m (Library.IntList.pushed m s xs x) s xs (Library.IntList.Action.push x)

Theseus.Library.IntList.Ready.reverse_effect {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  (h : Library.IntList.Ready m s xs) :
  Library.IntList.Effect m (Library.IntList.reversed m s xs) s xs Library.IntList.Action.reverse

Theseus.Library.IntList.Ready.clear_effect {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  (h : Library.IntList.Ready m s xs) :
  Library.IntList.Effect m (Library.IntList.cleared m s xs) s xs Library.IntList.Action.clear

Theseus.Library.IntList.Ready.pop_effect {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {n : Library.IntList.Node} {a : Addr} {g : Nat} {old : Int} {b : Block} (h : Library.IntList.Ready m s (n :: xs))
  (slot : Logic.Indexed.Slot m a b g Ty.int Phase.live (Value.num old))
  (away : ¬Library.IntList.footprint s (n :: xs) a.block) :
  Library.IntList.Effect m (Library.IntList.popped (Logic.Indexed.put m a b (Value.num n.value)) s n xs) s (n :: xs)
    (Library.IntList.Action.pop a g old)

Theseus.Library.IntList.Layout.dynamic {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {j : Nat} {arr : Bool} (h : Library.IntList.Layout m s xs) (own : Library.IntList.footprint s xs j) :
  Library.IntList.DynamicAt m j arr ↔ arr = false ∧ ∃ n, n ∈ xs ∧ n.root = j

Theseus.Library.IntList.issue {γ : Iris.GName} {f : Library.IntList.Fresh} {out : Memory}
  (born : Library.IntList.Created f out) (ready : Library.IntList.Ready out f.site []) :
  Logic.Indexed.heap γ f.before ∗ emp ⊢ |==> (Logic.Indexed.heap γ out ∗ Library.IntList.representation γ f.site [])

Theseus.Library.IntList.invoke_spec {p : Program} (link : Header.Linked Library.IntList.library p) :
  Library.IntList.Invoke p Library.IntList.concrete

Theseus.Library.IntList.construct_spec {p : Program} (link : Header.Linked Library.IntList.library p) :
  Library.IntList.Construct p Library.IntList.concrete

Theseus.Library.IntList.destroy_spec {p : Program} (link : Header.Linked Library.IntList.library p) :
  Library.IntList.Destroy p Library.IntList.concrete

Theseus.Library.IntList.implementation {p : Program} (link : Header.Linked Library.IntList.library p) :
  Library.IntList.Spec p Library.IntList.concrete

Theseus.Library.IntList.Trace.run {p : Program} {V : Library.IntList.View} {s : Library.IntList.Site} {d : Addr}
  {sc : List Scope} {m : Memory} {γ : Iris.GName} {k : Code} {vs : Stack} {w : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {xs : List Library.IntList.Node} {old : Int} {g : Nat} {actions : List Library.IntList.Action}
  (spec : Library.IntList.Spec p V) (src : Library.IntList.Trace.Inputs p V s d sc) (ok : Logic.Object.Ordinary k)
  (live : V.live m s xs) (scope : m.scopes = sc) (away : ¬Library.IntList.footprint s xs d.block)
  (legal : Library.IntList.Trace.Legal d g (Library.IntList.values xs) old actions)
  (room : m.blocks.size + Library.IntList.History.budget (Library.IntList.values xs) actions ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (ys : List Library.IntList.Node),
      V.live out s ys →
        Library.IntList.History V s m xs actions out ys →
          have result := Library.IntList.Trace.replay (Library.IntList.values xs) old vs actions;
          Logic.Indexed.heap γ out ∗ V.own γ s ys ∗ Logic.Indexed.integer γ d g result.fst ∗ R ⊢
            Logic.wp p (State.live k result.snd out) w Φ) :
  Logic.Indexed.heap γ m ∗ V.own γ s xs ∗ Logic.Indexed.integer γ d g old ∗ R ⊢
    Logic.wp p (State.live (List.flatMap src.code actions ++ k) vs m) w Φ
```

## Upstream index changes and overwrite model

```lean
Theseus.Library.Ring.rotate {m : Memory} {p : Program} {a d : Addr} {b c : Block} {g head cap : Nat} {i : Info}
  {k : Code} {vs stack : Stack} {order : List Nat} (link : Header.Linked Library.Ring.library p)
  (r : Library.Ring.Receiver m a b Library.Ring.ringName) (direct : b.arraySite = none)
  (capacity : Library.Ring.Word m b Library.Ring.capacityId cap)
  (field : ∃ f, List.find? (fun x => x.id == Library.Ring.headId) b.fields = some f ∧ f.binding = some d)
  (index : Logic.Indexed.Slot m d c g Ty.ulong Phase.live (Value.num ↑head)) (bound : head < cap) (limit : cap < 2 ^ 64)
  (hd : gather order stack = ([Value.ptr a], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.rotateName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.Method.padded (Library.Ring.shifted m d c cap head) 8))
    (Library.Ring.rotationEvents m)

Theseus.Library.Ring.increment_front {m : Memory} {p : Program} {a d z : Addr} {b c u : Block}
  {g h count head cap : Nat} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Receiver m a b Library.Ring.ringName)
  (direct : b.arraySite = none) (capacity : Library.Ring.Word m b Library.Ring.capacityId cap)
  (field : ∃ f, List.find? (fun x => x.id == Library.Ring.headId) b.fields = some f ∧ f.binding = some d)
  (index : Logic.Indexed.Slot m d c g Ty.ulong Phase.live (Value.num ↑head)) (bound : head < cap)
  (used : ∃ f, List.find? (fun x => x.id == Library.Ring.sizeId) b.fields = some f ∧ f.binding = some z)
  (size : Logic.Indexed.Slot m z u h Ty.ulong Phase.live (Value.num ↑count)) (apart : d.block ≠ z.block)
  (positive : 0 < count) (valid : count ≤ cap) (limit : cap < 2 ^ 64) (hd : gather order stack = ([Value.ptr a], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.incrementFrontName order :: k) stack m)
    (State.live k (Value.unit :: vs)
      (Library.Method.padded (Logic.Indexed.put (Library.Ring.shifted m d c cap head) z u (Value.num ↑(count - 1))) 8))
    (Library.Ring.rotationEvents m)

Theseus.Library.Ring.Indices.rotate_spec {s : Library.Ring.Indices} {m : Memory} {p : Program} {γ : Iris.GName}
  {k : Code} {vs : Stack} {head cap : Nat} (link : Header.Linked Library.Ring.library p) (live : s.live m)
  (bound : head < cap) (limit : cap < 2 ^ 64) (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p Library.Ring.rotateName [Value.ptr s.loc] m (s.own γ head cap cap) k vs
    (s.result γ m (Library.Circular.slot cap head 1) cap cap false)

Theseus.Library.Ring.Indices.advance_spec {s : Library.Ring.Indices} {m : Memory} {p : Program} {γ : Iris.GName}
  {k : Code} {vs : Stack} {head count cap : Nat} (link : Header.Linked Library.Ring.library p) (live : s.live m)
  (bound : head < cap) (positive : 0 < count) (valid : count ≤ cap) (limit : cap < 2 ^ 64)
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p Library.Ring.incrementFrontName [Value.ptr s.loc] m (s.own γ head count cap) k vs
    (s.result γ m (Library.Circular.slot cap head 1) (count - 1) cap true)

Theseus.Library.Ring.Indices.full_step {s : Library.Ring.Indices} {m : Memory} {p : Program} {γ : Iris.GName} {k : Code}
  {vs : Stack} {cap : Nat} {q : Library.Circular.Buffer Int} {xs : List Int}
  (link : Header.Linked Library.Ring.library p) (live : s.live m) (rep : Library.Circular.Represents q cap xs)
  (full : xs.length = cap) (x : Int) (limit : cap < 2 ^ 64) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 8 ≤ 2 ^ 31) :
  have next := Library.Ring.Model.push q x;
  Logic.Indexed.Invocation γ p Library.Ring.rotateName [Value.ptr s.loc] m (s.own γ q.head q.count q.capacity) k vs
    (s.result γ m next.head next.count q.capacity false)

Theseus.Library.Ring.Model.trace {α : Type} {n : Nat} {xs ys : List α} {q : Library.Circular.Buffer α}
  {ops : List (Library.Ring.Model.Op α)} (h : Library.Circular.Represents q n xs)
  (legal : Library.Ring.Model.Trace (Library.Ring.Model.Law n) xs ops ys) :
  ∃ out, Library.Ring.Model.Trace Library.Ring.Model.Effect q ops out ∧ Library.Circular.Represents out n ys

Theseus.Library.Ring.Model.overwrite {α : Type} {n : Nat} {xs : List α} {q : Library.Circular.Buffer α}
  (h : Library.Circular.Represents q n xs) (full : xs.length = n) (x : α) :
  (Library.Ring.Model.push q x).cells = q.cells.set q.head x ∧
    (Library.Ring.Model.push q x).head = Library.Circular.slot n q.head 1 ∧ (Library.Ring.Model.push q x).count = n

Theseus.Library.Ring.Model.distinguishes_fifo {α : Type} {n : Nat} {xs : List α} {x y : α}
  {q : Library.Circular.Buffer α} (h : Library.Circular.Represents q n (y :: xs)) (full : (y :: xs).length = n)
  (ne : x ≠ y) :
  q.step (Library.Fifo.Request.push x) = (Library.Fifo.Answer.pushed false, q) ∧
    (Library.Ring.Model.push q x).cells ≠ q.cells

Theseus.Library.Ring.Model.visit {α : Type} {n : Nat} {xs : List α} {q : Library.Circular.Buffer α}
  (h : Library.Circular.Represents q n xs) : Library.Ring.Model.order q = List.map some xs

Theseus.Library.Ring.Model.no_empty_pop {n : Nat} {x : Int} {ys : List Int} :
  ¬Library.Ring.Model.Law n [] (Library.Ring.Model.Op.pop x) ys

Theseus.Library.Ring.Model.reuse :
  ∃ q,
    Library.Ring.Model.Trace Library.Ring.Model.Effect (Library.Circular.Buffer.borrow [0] 1)
        [Library.Ring.Model.Op.push 10, Library.Ring.Model.Op.push 20, Library.Ring.Model.Op.iterate [20],
          Library.Ring.Model.Op.pop 20, Library.Ring.Model.Op.counts 0 1, Library.Ring.Model.Op.push 30,
          Library.Ring.Model.Op.front 30]
        q ∧
      Library.Circular.Represents q 1 [30]
```

## Exception ownership, handler return and linked cleanup

```lean
Theseus.Library.Catch.issue {m : Memory} {γ : Iris.GName} {x : Int} (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Dynamic.install m (Library.Dynamic.Rollback.errorBlock x)) ∗
        Library.Catch.rights γ m.blocks.size x)

Theseus.Library.Catch.prior {m : Memory} {j : Nat} (lt : j < m.blocks.size) :
  (Library.Catch.padded m).blocks[j]? = m.blocks[j]?

Theseus.Library.Catch.retire {m : Memory} {γ : Iris.GName} {j : Nat} {x : Int} (nz : j ≠ 0)
  (present : m.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x))) (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.Catch.rights γ j x ⊢
    |==> Logic.Indexed.heap γ (Library.Dynamic.released (Library.Catch.padded m) j)

Theseus.Library.Catch.bind {m : Memory} {x : Int} {id : String} (space : m.blocks.size < 2 ^ 31) :
  m.enter.bind id false (Value.num x) (some Ty.int) = Except.ok (Library.Catch.caught m id x)

Theseus.Library.Catch.leave {m : Memory} {x : Int} {id : String} :
  (Library.Catch.caught m id x).leave = Library.Catch.padded m

Theseus.Library.Catch.release {m : Memory} {j : Nat} {x : Int} {k : Code} {vs : Stack}
  (present : m.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (free : held (Library.Catch.object j) (Instr.jump Jump.ret :: k) = false) :
  releaseException (Library.Catch.object j) (Instr.jump Jump.ret :: k) vs m =
    State.live (Instr.jump Jump.ret :: k) vs (Library.Dynamic.released m j)

Theseus.Library.Catch.read_param {m : Memory} {p : Program} {x : Int} {id pos : String} (nz : m.blocks.size ≠ 0) :
  Logic.Eval p (Library.Catch.read id pos) (Library.Catch.caught m id x).enter (Value.num x)
    (Library.Catch.caught m id x).enter

Theseus.Library.Catch.return_value {m : Memory} {p : Program} {j : Nat} {x : Int} {id pos : String} {k : Code}
  {vs : Stack} (present : m.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x))) (nz : j ≠ 0)
  (space : m.blocks.size < 2 ^ 31) (free : held (Library.Catch.object j) (Instr.jump Jump.ret :: k) = false) :
  Logic.To p
    (State.live (Instr.propagate (Library.Catch.object j) :: Instr.handler (Library.Catch.handler id pos) vs :: k) [] m)
    (State.live (Instr.jump Jump.ret :: k) (Value.num x :: vs) (Library.Dynamic.released (Library.Catch.padded m) j))

Theseus.Library.Unique.Caller.handle {p : Program} {γ : Iris.GName} {m : Memory} {xs : List Library.Unique.Item}
  {post : Logic.Post} {x : Int} {j : Nat} {f : Library.Unique.Caller.File}
  (finish : Library.Unique.Caller.Finish p γ x post) (sc : m.scopes = [{ }, { }]) (nz : j ≠ 0)
  (live : m.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (only : ∀ (l : Nat) (b : Block), m.blocks[l]? = some (some b) → l = j) (space : m.blocks.size < 2 ^ 31) :
  Logic.Indexed.heap γ m ∗ Library.Catch.rights γ j x ⊢
    Logic.wp p (State.live (Instr.propagate (Library.Catch.object j) :: Library.Unique.Caller.pending f) [] m)
      (Library.Unique.entries xs) post

Theseus.Library.Unique.Caller.unwind {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs : List Library.Unique.Item} {post : Logic.Post} {x : Int} {f : Library.Unique.Caller.File} {i : Info}
  (finish : Library.Unique.Caller.Finish p γ x post) (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V [{ }, { }] m xs) (space : m.blocks.size + xs.length + 2 ≤ 2 ^ 31) :
  Logic.Indexed.heap γ m ∗ V.items γ xs ⊢
    Logic.wp p
      (State.live (Instr.throwValue i Ty.int :: Instr.drop :: Instr.leave :: Library.Unique.Caller.pending f)
        [Value.num x] m)
      [] post

Theseus.Library.Unique.Caller.read_throw {p : Program} {V : Library.Unique.View} {γ : Iris.GName} {m : Memory}
  {xs : List Library.Unique.Item} {post : Logic.Post} {x : Int} {j : Nat} {f : Library.Unique.Caller.File}
  {s : Library.Unique.Site} {i : Info} {pos call : String} (finish : Library.Unique.Caller.Finish p γ x post)
  (spec : Library.Unique.Spec p V)
  (c : Library.Unique.Caller.Context V [{ }, { }] m ({ site := s, held := some (j, x) } :: xs))
  (bound : m.lookup s.id = Except.ok (Value.loc s.loc)) (space : m.blocks.size + xs.length + 4 ≤ 2 ^ 31) :
  Library.Unique.Caller.Goal p V γ m ({ site := s, held := some (j, x) } :: xs)
    (Instr.exec (Stmt.eval (Expr.raise i (some (Library.Unique.Caller.read pos call s.id)))) ::
      Instr.leave :: Library.Unique.Caller.pending f)
    post

Theseus.Library.Unique.Caller.second {p : Program} {V : Library.Unique.View} {x y z : Int}
  {f : Library.Unique.Caller.File} (spec : Library.Unique.Spec p V) (entry : Library.Unique.Caller.EntryB p f x y z)
  (ab : f.a ≠ f.b) (ac : f.a ≠ f.c) (bc : f.b ≠ f.c) (fx : Logic.Fits x) (fy : Logic.Fits y) (fz : Logic.Fits z) :
  Library.Unique.Caller.Complete p y

Theseus.Library.Unique.Client.second_owner {p : Program} {V : Library.Unique.View}
  (entry : Library.Unique.Caller.EntryB p Library.Unique.Client.secondFile 10 20 22) (spec : Library.Unique.Spec p V) :
  Library.Unique.Caller.Complete p 20

Theseus.Library.Unique.Client.callerB {p : Program} {V : Library.Unique.View}
  (entry : Library.Unique.Caller.EntryB p Library.Unique.Client.secondFile 10 20 22) (spec : Library.Unique.Spec p V) :
  Logic.VerifiedMain p (fun x => x = 20) fun x => False

Theseus.Library.Unique.completeB : Library.Unique.Caller.Complete Library.Unique.programB 20

Theseus.Library.Unique.verifiedB : Logic.VerifiedMain Library.Unique.programB (fun x => x = 20) fun x => False

Theseus.Library.Unique.safeB : Logic.NormalResult Library.Unique.programB 20

Theseus.Library.Unique.onlyB {o : Outcome} (path : OutcomeOf Library.Unique.programB o) : o = Outcome.normal 20

Theseus.Library.Unique.exactB (o : Outcome) : OutcomeOf Library.Unique.programB o ↔ o = Outcome.normal 20

Theseus.Library.Unique.reject_old_destination :
  ¬Logic.VerifiedMain Library.Unique.programB (fun x => x = 10) fun x => False
```

## Scalar teardown, list callers and MiniVector linkage

```lean
Theseus.Library.ScalarExit.destroy {p : Program} {j : Nat} {b : Block} {m : Memory} {k : Code} {vs : Stack}
  (simple : Library.ScalarExit.Simple b) (nz : j ≠ 0) (present : m.blocks[j]? = some (some b)) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc { block := j }) :: k) vs m)
    (State.live k vs (Library.Dynamic.released m j))

Theseus.Library.IntList.Caller.declared {f : Library.IntList.Caller.File} {m out : Memory} {V : Library.IntList.View}
  {z : Int} (names : f.Distinct) (one : Library.IntList.Created (Library.IntList.Caller.first f) m)
  (left : V.live m (Library.IntList.Caller.first f).site [])
  (two : Library.IntList.Created (Library.IntList.Caller.second f m) out)
  (right : V.live out (Library.IntList.Caller.second f m).site []) :
  have loc := Library.IntList.Caller.cell f m out;
  Library.IntList.Caller.Context V (loc.install (loc.liveInt z)) f (Library.IntList.Caller.positions f m out) [] []

Theseus.Library.IntList.Caller.Pair.after {V : Library.IntList.View} {m out : Memory} {j : Nat}
  {s t : Library.IntList.Site} {xs ys : List Library.IntList.Node} {a : Library.IntList.Action}
  (c : Library.IntList.Caller.Pair V m j s t xs ys) (live : V.live out s (a.next m xs))
  (step : Library.IntList.Effect m out s xs a) (extra : ∀ (i : Nat), a.extra i → i = j) :
  Library.IntList.Caller.Pair V out j s t (a.next m xs) ys

Theseus.Library.IntList.Caller.Complete.verified {p : Program} {answer : Int}
  (run : Library.IntList.Caller.Complete p answer) : Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.IntList.Caller.start {p : Program} {V : Library.IntList.View} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {old : Int} {post : Logic.Post} {k : Code} (spec : Library.IntList.Spec p V)
  (names : f.Distinct) (fits : Logic.Fits old)
  (next :
    ∀ (out : Memory) (r : Library.IntList.Caller.Places),
      Library.IntList.Caller.Context V out f r [] [] →
        out.blocks.size = 1 + 3 + 3 + 1 → Library.IntList.Caller.Goal p V γ out f r [] [] old k post) :
  Logic.initialWorld γ (State.live [] [] { }) ⊢
    Logic.wp p
      (State.live
        (Instr.exec (f.constructor 4 f.a) :: Instr.exec (f.constructor 5 f.b) :: Instr.exec (f.output old) :: k) []
        { }.enter)
      [] post

Theseus.Library.Mini.linked : Header.Linked Library.Mini.library Library.Mini.program

Theseus.Library.Mini.witness : OutcomeOf Library.Mini.program (Outcome.normal 42)
```

## Repeated observations and independent disposal witnesses

```lean
Theseus.Library.Unique.Caller.observe_empty {p : Program} {V : Library.Unique.View} {x : Int}
  {f : Library.Unique.Caller.File} {m : Memory} {a b : Library.Unique.Site} {γ : Iris.GName} {post : Logic.Post}
  {row j n : Nat} (spec : Library.Unique.Spec p V) (finish : Library.Unique.Caller.Finish p γ x post)
  (c : Library.Unique.Caller.Context V [{ }] m [{ site := b, held := some (j, x) }, { site := a, held := none }])
  (ne : a.id ≠ b.id) (space : m.blocks.size + n + 3 ≤ 2 ^ 31) :
  Library.Unique.Caller.Goal p V γ m [{ site := b, held := some (j, x) }, { site := a, held := none }]
    (List.map Instr.exec (f.observations a.id b.id row n) ++ Library.Unique.Caller.normal) post

Theseus.Library.Unique.Caller.moves {p : Program} {V : Library.Unique.View} {x : Int} {f : Library.Unique.Caller.File}
  {n : Nat} (spec : Library.Unique.Spec p V) (entry : Library.Unique.Caller.EntryMoves p f x n) (distinct : f.a ≠ f.b)
  (fits : Logic.Fits x) (room : n + 14 ≤ 2 ^ 31) : Library.Unique.Caller.Complete p x

Theseus.Library.Unique.Events.moved_witness {p : Program} {fuel : Nat} {result : Int}
  (done : run p fuel (initial p) = some (Outcome.normal result))
  (tested : Library.Unique.Events.moved (AllocationTrace.record p fuel (initial p)) = true) :
  ∃ a,
    AllocationTrace.Projection p Policy.all (initial p)
      [AllocationTrace.Event.acquire { block := a, array := false, extent := 1 },
        AllocationTrace.Event.release { block := a, array := false, extent := 1 }, AllocationTrace.Event.boundary []]
      (State.final (Outcome.normal result))

Theseus.Library.Unique.Events.order_witness {p : Program} {fuel : Nat} {result : Int}
  (done : run p fuel (initial p) = some (Outcome.normal result))
  (tested : Library.Unique.Events.order (AllocationTrace.record p fuel (initial p)) = true) :
  ∃ a b c,
    a ≠ b ∧
      a ≠ c ∧
        b ≠ c ∧
          AllocationTrace.Projection p Policy.all (initial p)
            [AllocationTrace.Event.acquire { block := a, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := b, array := false, extent := 1 },
              AllocationTrace.Event.release { block := a, array := false, extent := 1 },
              AllocationTrace.Event.acquire { block := c, array := false, extent := 1 },
              AllocationTrace.Event.release { block := c, array := false, extent := 1 },
              AllocationTrace.Event.release { block := b, array := false, extent := 1 },
              AllocationTrace.Event.boundary []]
            (State.final (Outcome.normal result))
```

## List calls and early return

```lean
Theseus.Library.IntList.Caller.root (s : Library.IntList.Site) (xs : List Library.IntList.Node) :
  Library.IntList.footprint s xs s.root

Theseus.Library.IntList.Caller.Context.actions {V : Library.IntList.View} {m : Memory} {f : Library.IntList.Caller.File}
  {r : Library.IntList.Caller.Places} {xs ys : List Library.IntList.Node} {b : Block}
  (c : Library.IntList.Caller.Context V m f r xs ys) (present : m.blocks[r.result]? = some (some b)) :
  m.actions =
    [("", Value.loc r.out), (Library.IntList.dtorName, Value.loc (r.b f).loc),
      (Library.IntList.dtorName, Value.loc (r.a f).loc)]

Theseus.Library.IntList.Caller.Context.exit {p : Program} {V : Library.IntList.View} {m : Memory}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {xs ys : List Library.IntList.Node}
  {answer : Int} {b : Block} (c : Library.IntList.Caller.Context V m f r xs ys)
  (present : m.blocks[r.result]? = some (some b)) (nz : r.result ≠ 0) :
  Logic.To p (State.live (Instr.leave :: Library.IntList.Caller.ending) [Value.num answer] m)
    (State.live
      (Library.IntList.Caller.unwind (r.b f) (Library.IntList.Caller.unwind (r.a f) Library.IntList.Caller.expiry))
      [Value.num answer] (Library.Dynamic.released m r.result))

Theseus.Library.IntList.Caller.released_frame {V : Library.IntList.View} {m : Memory} {xs : List Library.IntList.Node}
  {j : Nat} {s : Library.IntList.Site} (live : V.live m s xs) (outside : ¬Library.IntList.footprint s xs j)
  (nz : j ≠ 0) : V.live (Library.Dynamic.released m j) s xs

Theseus.Library.IntList.Caller.released_cover {V : Library.IntList.View} {m : Memory}
  {xs ys : List Library.IntList.Node} {b : Block} {j : Nat} {s t : Library.IntList.Site}
  (h : Library.IntList.Caller.Pair V m j s t xs ys) (present : m.blocks[j]? = some (some b)) {i : Nat} {c : Block}
  (live : (Library.Dynamic.released m j).blocks[i]? = some (some c)) :
  Library.IntList.footprint s xs i ∨ Library.IntList.footprint t ys i

Theseus.Library.IntList.Caller.survivor {m out : Memory} {ys : List Library.IntList.Node} {b : Block} {i : Nat}
  {t : Library.IntList.Site} (step : Library.IntList.Destroyed t ys m out) (live : out.blocks[i]? = some (some b)) :
  m.blocks[i]? = some (some b) ∧ ¬Library.IntList.footprint t ys i

Theseus.Library.IntList.Caller.exit_frame {V : Library.IntList.View} {m out : Memory}
  {xs ys : List Library.IntList.Node} {s t : Library.IntList.Site} (live : V.live m s xs)
  (step : Library.IntList.Destroyed t ys m out)
  (apart : ∀ (j : Nat), Library.IntList.footprint s xs j → ¬Library.IntList.footprint t ys j)
  (guard : out.blocks[0]? = some none) : V.live out s xs

Theseus.Library.IntList.Caller.leave_inactive {m : Memory} {sc : Scope} (scope : m.scopes = [sc, { }])
  (clean : Library.IntList.Caller.reclaimed m) : m.leave = { blocks := m.blocks }

Theseus.Library.IntList.Caller.exit_one {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {s : Library.IntList.Site} {answer : Int} {post : Logic.Post} {k : Code} {xs : List Library.IntList.Node}
  {hist : Logic.Word} {F : Logic.Assertion} (spec : Library.IntList.Spec p V) (live : V.live m s xs)
  (room : m.blocks.size + 2 + xs.length ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Destroyed s xs m out →
        out.blocks[0]? = some none →
          Logic.Indexed.heap γ out ∗ F ⊢
            Logic.wp p (State.live k [Value.num answer] out)
              (hist ++
                [RollbackTrace.Event.entered { addr := s.loc, generation := 0, dtor := Library.IntList.dtorName }])
              post) :
  Logic.Indexed.heap γ m ∗ V.own γ s xs ∗ F ⊢
    Logic.wp p (State.live (Library.IntList.Caller.unwind s k) [Value.num answer] m) hist post

Theseus.Library.IntList.Caller.leave {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {answer : Int} {post : Logic.Post}
  {xs ys : List Library.IntList.Node} (last : Library.IntList.Caller.Finish p γ answer post)
  (spec : Library.IntList.Spec p V) (c : Library.IntList.Caller.Context V m f r xs ys)
  (room : m.blocks.size + 2 + ys.length + 2 + xs.length ≤ 2 ^ 31) :
  Logic.Indexed.heap γ m ∗
      V.own γ (r.a f) xs ∗
        V.own γ (r.b f) ys ∗
          Logic.Indexed.owner γ r.result Storage.auto Ty.int 1 ∗ Logic.Indexed.integer γ r.out 0 answer ⊢
    Logic.wp p (State.live (Instr.leave :: Library.IntList.Caller.ending) [Value.num answer] m) [] post

Theseus.Library.IntList.Caller.pop {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Library.IntList.Node} {row : Nat} {reply : Expr} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r xs ys) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + Library.IntList.Caller.cost xs ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r xs.tail ys →
        out.blocks.size = m.blocks.size + Library.IntList.Caller.cost xs →
          Library.IntList.Caller.Goal p V γ out f r xs.tail ys ((Library.IntList.values xs).headD old)
            (Library.IntList.Caller.selected xs reply k) post) :
  Library.IntList.Caller.Goal p V γ m f r xs ys old (Instr.exec (f.pop row reply) :: k) post

Theseus.Library.IntList.Caller.skip {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old : Int} {post : Logic.Post} {k : Code}
  {ys : List Library.IntList.Node} {row : Nat} {reply : Expr} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r [] ys) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r [] ys →
        out.blocks.size = m.blocks.size + 1 → Library.IntList.Caller.Goal p V γ out f r [] ys old k post) :
  Library.IntList.Caller.Goal p V γ m f r [] ys old (Instr.exec (f.pop row reply) :: k) post

Theseus.Library.IntList.Caller.early {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old : Int} {post : Logic.Post}
  {xs ys : List Library.IntList.Node} {n : Library.IntList.Node} {row : Nat} {fallback : Expr}
  (last : Library.IntList.Caller.Finish p γ n.value post) (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r (n :: xs) ys)
  (room : m.blocks.size + 2 + 2 + ys.length + 2 + xs.length ≤ 2 ^ 31) :
  Library.IntList.Caller.Goal p V γ m f r (n :: xs) ys old
    (Instr.exec (f.pop row (Library.IntList.Caller.value (f.pos row 36) f.out)) ::
      Instr.exec (Stmt.ret (some fallback)) :: Library.IntList.Caller.normal)
    post

Theseus.Library.IntList.Caller.receiver {p : Program} {V : Library.IntList.View} {m : Memory} {s : Library.IntList.Site}
  {xs : List Library.IntList.Node} (live : V.live m s xs) (name : m.lookup s.id = Except.ok (Value.loc s.loc))
  (pos : String) : Logic.Eval p (Library.IntList.Caller.addr pos s.id) m (Value.ptr s.loc) m

Theseus.Library.IntList.Caller.literal {p : Program} {m : Memory} {x : Int} (pos : String) (fit : Logic.Fits x) :
  Logic.Eval p (Library.IntList.Caller.lit pos x) m (Value.num x) m

Theseus.Library.IntList.Caller.push_left {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old x : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Library.IntList.Node} {row : Nat} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r xs ys) (fit : Logic.Fits x) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 8 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r ((Library.IntList.Action.push x).next m xs) ys →
        out.blocks.size = m.blocks.size + 8 →
          Library.IntList.Caller.Goal p V γ out f r ((Library.IntList.Action.push x).next m xs) ys old k post) :
  Library.IntList.Caller.Goal p V γ m f r xs ys old (Instr.exec (f.push row f.a x) :: k) post

Theseus.Library.IntList.Caller.push_right {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old x : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Library.IntList.Node} {row : Nat} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r xs ys) (fit : Logic.Fits x) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 8 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r xs ((Library.IntList.Action.push x).next m ys) →
        out.blocks.size = m.blocks.size + 8 →
          Library.IntList.Caller.Goal p V γ out f r xs ((Library.IntList.Action.push x).next m ys) old k post) :
  Library.IntList.Caller.Goal p V γ m f r xs ys old (Instr.exec (f.push row f.b x) :: k) post

Theseus.Library.IntList.Caller.reverse {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Library.IntList.Node} {row : Nat} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r xs ys) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + (xs.length + 2) ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r xs.reverse ys →
        out.blocks.size = m.blocks.size + (xs.length + 2) →
          Library.IntList.Caller.Goal p V γ out f r xs.reverse ys old k post) :
  Library.IntList.Caller.Goal p V γ m f r xs ys old (Instr.exec (f.unit row Library.IntList.reverseName) :: k) post

Theseus.Library.IntList.Caller.clear {p : Program} {V : Library.IntList.View} {m : Memory} {γ : Iris.GName}
  {f : Library.IntList.Caller.File} {r : Library.IntList.Caller.Places} {old : Int} {post : Logic.Post} {k : Code}
  {xs ys : List Library.IntList.Node} {row : Nat} (spec : Library.IntList.Spec p V)
  (c : Library.IntList.Caller.Context V m f r xs ys) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + (xs.length + 1) ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.IntList.Caller.Context V out f r [] ys →
        out.blocks.size = m.blocks.size + (xs.length + 1) →
          Library.IntList.Caller.Goal p V γ out f r [] ys old k post) :
  Library.IntList.Caller.Goal p V γ m f r xs ys old (Instr.exec (f.unit row Library.IntList.clearName) :: k) post
```

## Typed indexing and pointer array ownership

```lean
Theseus.Logic.Indexed.eval_index {p : Program} {m : Memory} {a : Addr} {b : Block} {g j : Nat} {w : Value} {info : Info}
  {l r : Expr} {t : Ty} (ptr : Logic.Eval p l m (Value.ptr a) m) (idx : Logic.Eval p r m (Value.num ↑j) m)
  (cell : Logic.Indexed.Slot m { block := a.block, index := a.index + j } b g t Phase.live w)
  (scalar : b.elements = none) :
  Logic.Eval p (Expr.binary info "[]" l r) m (Value.loc { block := a.block, index := a.index + j }) m

Theseus.Library.Dynamic.free_typed {m : Memory} {j n : Nat} {b : Block} {arr : Bool} {t : Ty} {i : Info} {p : Program}
  {k : Code} {vs : Stack} (a : Logic.Indexed.Allocation m j b (Storage.dynamic arr) t n)
  (plain : Library.Dynamic.Plain b) (single : arr = false → n = 1) :
  Logic.To p (State.live (Instr.free i arr :: k) (Value.ptr { block := j } :: vs) m)
    (State.live k (Value.unit :: vs) (Library.Dynamic.released m j))

Theseus.Library.Dynamic.PointerArray.reserve {m : Memory} {t : Ty} {n : Nat} (scope : Library.Dynamic.Scoped m)
  (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  m.reserveScalarArray t.ptr n =
    Except.ok (Library.Dynamic.staged m (Library.Dynamic.PointerArray.reserved t n), Library.Dynamic.addr m)

Theseus.Library.Dynamic.PointerArray.fill {m : Memory} {t : Ty} {n : Nat} (nz : m.blocks.size ≠ 0) :
  (Library.Dynamic.staged m (Library.Dynamic.PointerArray.reserved t n)).fillScalarTail (Library.Dynamic.addr m) 0
      (Value.ptr Addr.null) =
    Except.ok (Library.Dynamic.staged m (Library.Dynamic.PointerArray.empty t n))

Theseus.Library.Dynamic.PointerArray.publish {m : Memory} {t : Ty} {n : Nat} (scope : Library.Dynamic.Scoped m)
  (nz : m.blocks.size ≠ 0) :
  (Library.Dynamic.staged m (Library.Dynamic.PointerArray.empty t n)).releaseScalarArray (Library.Dynamic.addr m) =
    Except.ok (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n))

Theseus.Library.Dynamic.PointerArray.allocate {m : Memory} {p : Program} {i ai : Info} {e : Expr} {t : Ty} {n k : Nat}
  (type : i.ty = t.ptr.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m) (elem : ai.ty = t.ptr.array k)
  (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  Logic.Eval p (Expr.newObj i (some e) (some (Expr.initList ai []))) m (Value.ptr (Library.Dynamic.addr m))
    (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n))

Theseus.Library.Dynamic.PointerArray.allocation {m : Memory} {t : Ty} {n : Nat} (nz : m.blocks.size ≠ 0) :
  Logic.Indexed.Allocation (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n)) m.blocks.size
    (Library.Dynamic.PointerArray.empty t n) (Storage.dynamic true) t.ptr n

Theseus.Library.Dynamic.PointerArray.plain (t : Ty) (n : Nat) :
  Library.Dynamic.Plain (Library.Dynamic.PointerArray.empty t n)

Theseus.Library.Dynamic.PointerArray.slot {m : Memory} {t : Ty} {n j : Nat} (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (lt : j < n) :
  Logic.Indexed.Slot (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n))
    { block := m.blocks.size, index := j } (Library.Dynamic.PointerArray.empty t n) 0 t.ptr Phase.live
    (Value.ptr Addr.null)

Theseus.Library.Dynamic.PointerArray.delete {m start : Memory} {p : Program} {i : Info} {e : Expr} {t : Ty} {n j : Nat}
  {b : Block} (ptr : Logic.Eval p e start (Value.ptr { block := j }) m)
  (a : Logic.Indexed.Allocation m j b (Storage.dynamic true) t.ptr n) (simple : Library.Dynamic.Plain b) :
  Logic.Eval p (Expr.deleteObj i true e) start Value.unit (Library.Dynamic.released m j)

Theseus.Library.Dynamic.PointerArray.issue {γ : Iris.GName} {m : Memory} (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (t : Ty) (n : Nat) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n)) ∗
        Logic.Indexed.owner γ m.blocks.size (Storage.dynamic true) t.ptr n ∗
          Library.Dynamic.PointerArray.cells γ (Library.Dynamic.addr m) t (List.replicate n Addr.null))

Theseus.Library.Dynamic.PointerArray.borrow_only {m : Memory} (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
  (t : Ty) (n : Nat) :
  ¬∀ (γ : Iris.GName),
      Logic.Indexed.heap γ (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n)) ∗
          Library.Dynamic.PointerArray.cells γ (Library.Dynamic.addr m) t (List.replicate n Addr.null) ⊢
        |==>
          Logic.Indexed.heap γ
            (Library.Dynamic.released (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n))
              m.blocks.size)

Theseus.Library.Dynamic.PointerArray.new_rule {γ : Iris.GName} {m : Memory} {p : Program} {i ai : Info} {e : Expr}
  {t : Ty} {n k : Nat} (type : i.ty = t.ptr.ptr) (bound : Logic.Eval p e m (Value.num ↑n) m)
  (elem : ai.ty = t.ptr.array k) (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  Logic.Indexed.Expression γ p (Expr.newObj i (some e) (some (Expr.initList ai []))) m iprop(emp)
    (Library.Dynamic.PointerArray.initialized γ m t n)

Theseus.Library.Dynamic.PointerArray.delete_rule {γ : Iris.GName} {m : Memory} {p : Program} {i : Info} {e : Expr}
  {t : Ty} {j : Nat} {xs : List Addr} (ptr : Logic.Eval p e m (Value.ptr { block := j }) m)
  (simple : Library.Dynamic.Simple m j) :
  Logic.Indexed.Expression γ p (Expr.deleteObj i true e) m
    iprop(Logic.Indexed.owner γ j (Storage.dynamic true) t.ptr xs.length ∗
        Library.Dynamic.PointerArray.cells γ { block := j } t xs)
    (Library.Dynamic.freed m j)

Theseus.Library.Dynamic.PointerArray.focus {γ : Iris.GName} {t : Ty} {k : Nat} {a d : Addr} {xs : List Addr}
  (atIndex : xs[k]? = some d) :
  Library.Dynamic.PointerArray.cells γ a t xs ⊢
    Logic.Indexed.cell γ (Logic.Indexed.advance a k) 0 t.ptr Phase.live (Value.ptr d) ∗
      ∀ next,
        Logic.Indexed.cell γ (Logic.Indexed.advance a k) 0 t.ptr Phase.live (Value.ptr next) -∗
          Library.Dynamic.PointerArray.cells γ a t (xs.set k next)

Theseus.Library.Dynamic.PointerArray.update {γ : Iris.GName} {m : Memory} {t : Ty} {k : Nat} {a d : Addr} {b : Block}
  {xs : List Addr} (old : xs[k]? = some d)
  (present : Logic.Indexed.Slot m (Logic.Indexed.advance a k) b 0 t.ptr Phase.live (Value.ptr d)) (next : Addr) :
  Logic.Indexed.heap γ m ∗ Library.Dynamic.PointerArray.cells γ a t xs ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.put m (Logic.Indexed.advance a k) b (Value.ptr next)) ∗
        Library.Dynamic.PointerArray.cells γ a t (xs.set k next))

Theseus.Library.Dynamic.PointerArray.Table.fresh {m : Memory} (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
  (t : Ty) (n : Nat) :
  Library.Dynamic.PointerArray.Table (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty t n)) m.blocks.size
    t (Library.Dynamic.PointerArray.empty t n) (List.replicate n Addr.null)

Theseus.Library.Dynamic.PointerArray.Table.transport {m out : Memory} {t : Ty} {j : Nat} {b : Block} {xs : List Addr}
  (h : Library.Dynamic.PointerArray.Table m j t b xs) (same : out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) : Library.Dynamic.PointerArray.Table out j t b xs

Theseus.Library.Dynamic.PointerArray.Table.offset {m : Memory} {t : Ty} {j i : Nat} {b : Block} {xs : List Addr}
  (h : Library.Dynamic.PointerArray.Table m j t b xs) (le : i ≤ xs.length) :
  m.offset (Value.ptr { block := j }) ↑i = Except.ok (Value.ptr { block := j, index := i })

Theseus.Library.Dynamic.PointerArray.Table.past {m : Memory} {t : Ty} {j : Nat} {b : Block} {xs : List Addr}
  (h : Library.Dynamic.PointerArray.Table m j t b xs) :
  m.load (Value.loc { block := j, index := xs.length }) = Except.error (Fault.ub "out-of-bounds access")

Theseus.Library.Dynamic.PointerArray.Table.at_index {p : Program} {m : Memory} {t : Ty} {j i : Nat} {b : Block}
  {xs : List Addr} {d : Addr} {l r : Expr} {ia : Info} (h : Library.Dynamic.PointerArray.Table m j t b xs)
  (base : Logic.Eval p l m (Value.ptr { block := j }) m) (idx : Logic.Eval p r m (Value.num ↑i) m)
  (atIndex : xs[i]? = some d) : Logic.Eval p (Expr.binary ia "[]" l r) m (Value.loc { block := j, index := i }) m

Theseus.Library.Dynamic.PointerArray.Table.read {p : Program} {m : Memory} {t : Ty} {j i : Nat} {b : Block}
  {xs : List Addr} {d : Addr} {l r : Expr} {ia ib : Info} (h : Library.Dynamic.PointerArray.Table m j t b xs)
  (base : Logic.Eval p l m (Value.ptr { block := j }) m) (idx : Logic.Eval p r m (Value.num ↑i) m)
  (atIndex : xs[i]? = some d) : Logic.Eval p (Expr.cast ib "LValueToRValue" (Expr.binary ia "[]" l r)) m (Value.ptr d) m

Theseus.Library.Dynamic.PointerArray.Table.set {m : Memory} {t : Ty} {j i : Nat} {b : Block} {xs : List Addr} {d : Addr}
  (h : Library.Dynamic.PointerArray.Table m j t b xs) (atIndex : xs[i]? = some d) (next : Addr) :
  Library.Dynamic.PointerArray.Table (Logic.Indexed.put m { block := j, index := i } b (Value.ptr next)) j t
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := b.cells.insert i (Value.ptr next),
      scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
      destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
      arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
      zeroed := b.zeroed }
    (xs.set i next)
```

## Independent list callers and exact results

```lean
Theseus.Library.IntList.Caller.script {p : Program} {V : Library.IntList.View} {f : Library.IntList.Caller.File}
  {u : Library.IntList.Caller.Input} (entry : Library.IntList.Caller.Entry p f u) (distinct : f.Distinct)
  (fits : u.Fits) (spec : Library.IntList.Spec p V) : Library.IntList.Caller.Complete p u.answer

Theseus.Library.IntList.Client.complete {p : Program} {V : Library.IntList.View} {f : Library.IntList.Caller.File}
  {u : Library.IntList.Caller.Input} (entry : Library.IntList.Caller.Entry p f u) (distinct : f.Distinct)
  (fits : u.Fits) (spec : Library.IntList.Spec p V) : Library.IntList.Caller.Complete p u.answer

Theseus.Library.IntList.Client.verify {p : Program} {V : Library.IntList.View} {f : Library.IntList.Caller.File}
  {u : Library.IntList.Caller.Input} (entry : Library.IntList.Caller.Entry p f u) (distinct : f.Distinct)
  (fits : u.Fits) (spec : Library.IntList.Spec p V) : Logic.VerifiedMain p (fun x => x = u.answer) fun x => False

Theseus.Library.IntList.entry :
  Library.IntList.Caller.Entry Library.IntList.program Library.IntList.file Library.IntList.input

Theseus.Library.IntList.complete : Library.IntList.Caller.Complete Library.IntList.program 42

Theseus.Library.IntList.verified : Logic.VerifiedMain Library.IntList.program (fun x => x = 42) fun x => False

Theseus.Library.IntList.safe : Logic.NormalResult Library.IntList.program 42

Theseus.Library.IntList.only {o : Outcome} (path : OutcomeOf Library.IntList.program o) : o = Outcome.normal 42

Theseus.Library.IntList.exact_result (o : Outcome) : OutcomeOf Library.IntList.program o ↔ o = Outcome.normal 42

Theseus.Library.IntList.reject_unreversed : ¬Logic.VerifiedMain Library.IntList.program (fun x => x = 20) fun x => False

Theseus.Library.IntList.reject_foreign_head :
  ¬Logic.VerifiedMain Library.IntList.program (fun x => x = 9) fun x => False

Theseus.Library.IntList.reject_alias (s : Library.IntList.Site) (n : Library.IntList.Node)
  (xs : List Library.IntList.Node) (g : Nat) (old : Int) : ¬(Library.IntList.Action.pop n.data g old).valid s (n :: xs)
```

## Ring overwrite rules and reached applications

```lean
Theseus.Logic.Indexed.issue_checked {γ : Iris.GName} {m : Memory} {xs : Logic.Batch}
  (unique : (List.map Prod.fst xs).Nodup) (success : (Logic.Indexed.checkBatch m xs).isSome = true) :
  Logic.Indexed.heap γ { } ⊢ |==> (Logic.Indexed.heap γ m ∗ Logic.tickets γ xs)

Theseus.Library.Ring.back_ref {p : Program} {m : Memory} {a base : Addr} {b : Block} {head count cap : Nat} {k : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.ringName) (direct : b.arraySite = none)
  (index : Library.Ring.Word m b Library.Ring.headId head) (size : Library.Ring.Word m b Library.Ring.sizeId count)
  (capacity : Library.Ring.Word m b Library.Ring.capacityId cap) (pos : 0 < cap) (positive : 0 < count)
  (fits : head + count < 2 ^ 64) (data : Library.Ring.Data m b base) (range : Logic.Indexed.Range m base cap)
  (hd : gather order stack = ([Value.ptr a], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 8 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.backRefName order :: k) stack m)
    (State.live k (Value.loc (Logic.Indexed.advance base (Library.Circular.slot cap head (count - 1))) :: vs)
      (Library.Method.padded m 8))
    (Library.Ring.rotationEvents m)

Theseus.Library.Ring.Overload.back {p : Program} {s : Library.Ring.Site} {d : Addr} {m : Memory}
  {q : Library.Circular.Buffer Int} {b c u : Block} {i : Info} {k : Code} {vs : Stack} (form : Library.Ring.Overload)
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Ready s m q b c u) (bound : q.head < q.capacity)
  (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2 ^ 32) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + Library.Ring.Overload.cost q ≤ 2 ^ 31) :
  have mid := Library.Ring.edit s m q c u;
  Logic.Segment p
    (State.live (Instr.eval (Expr.call i Library.Ring.backRefName [Library.Ring.Source.address form.dest]) :: k) vs
      (form.body s d mid (Library.Ring.Overload.prepCost q)))
    (State.live k (Value.loc (Library.Ring.Overload.target s q) :: vs)
      (form.body s d mid (Library.Ring.Overload.prepCost q + 8)))
    (Library.Ring.Overload.saveEvents m q)

Theseus.Library.Ring.Overload.save_value {p : Program} {s : Library.Ring.Site} {d : Addr} {m : Memory}
  {q : Library.Circular.Buffer Int} {b c u f z : Block} {k : Code} {vs : Stack} {g : Nat} {x y : Int}
  (form : Library.Ring.Overload) (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Ready s m q b c u)
  (bound : q.head < q.capacity) (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2 ^ 32)
  (input : Logic.Indexed.Slot m d f g Ty.int Phase.live (Value.num x))
  (cell : Logic.Indexed.Slot m (Library.Ring.Overload.target s q) z s.gen Ty.int Phase.live (Value.num y))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + Library.Ring.Overload.cost q ≤ 2 ^ 31) :
  Logic.Segment p
    (State.live (Instr.exec form.save :: k) vs
      (form.body s d (Library.Ring.edit s m q c u) (Library.Ring.Overload.prepCost q)))
    (State.live k vs
      (form.body s d (Library.Ring.Overload.stored s m q c u z x) (Library.Ring.Overload.prepCost q + 8)))
    (Library.Ring.Overload.saveEvents m q)

Theseus.Library.Ring.Overload.push {p : Program} {s : Library.Ring.Site} {d : Addr} {m : Memory}
  {q : Library.Circular.Buffer Int} {b c u f z : Block} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat}
  {g : Nat} {x y : Int} (form : Library.Ring.Overload) (link : Header.Linked Library.Ring.library p)
  (r : Library.Ring.Ready s m q b c u) (bound : q.head < q.capacity) (valid : q.count ≤ q.capacity)
  (limit : q.capacity ≤ 2 ^ 32) (input : Logic.Indexed.Slot m d f g Ty.int Phase.live (Value.num x))
  (cell : Logic.Indexed.Slot m (Library.Ring.Overload.target s q) z s.gen Ty.int Phase.live (Value.num y))
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc d], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + Library.Ring.Overload.cost q ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i form.name order :: k) stack m)
    (State.live k (Value.unit :: vs)
      (Library.Method.padded (Library.Ring.Overload.stored s m q c u z x) (Library.Ring.Overload.cost q)))
    (Library.Ring.Overload.events m q)

Theseus.Library.Ring.Overload.full_cost {m : Memory} {q : Library.Circular.Buffer Int} (h : q.count = q.capacity) :
  Library.Ring.Overload.cost q = 18 ∧
    Library.Ring.Overload.events m q =
      [RollbackTrace.Event.adopted { addr := { block := m.blocks.size + 6 }, generation := 0, dtor := "" },
        RollbackTrace.Event.adopted { addr := { block := m.blocks.size + 14 }, generation := 0, dtor := "" }]

Theseus.Library.Ring.Overload.spare_cost {m : Memory} {q : Library.Circular.Buffer Int} (h : q.count < q.capacity) :
  Library.Ring.Overload.cost q = 11 ∧
    Library.Ring.Overload.events m q =
      [RollbackTrace.Event.adopted { addr := { block := m.blocks.size + 7 }, generation := 0, dtor := "" }]

Theseus.Library.Ring.Live.address {s : Library.Ring.Site} {m : Memory} {n : Nat} (l : Library.Ring.Live s n m) :
  m.address (Value.loc s.loc) = Except.ok (Value.ptr s.loc)

Theseus.Library.Ring.Live.extend {s : Library.Ring.Site} {m out : Memory} {n : Nat} (l : Library.Ring.Live s n m)
  (keep : ∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) (rt : out.constantFloor = none) :
  Library.Ring.Live s n out

Theseus.Library.Ring.Live.stable {s : Library.Ring.Site} {m out : Memory} {n d : Nat} {W : Nat → Prop}
  (l : Library.Ring.Live s n m) (step : Logic.Indexed.Changes m out d W) : Library.Ring.Live s n out

Theseus.Library.Ring.ready {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory} {γ : Iris.GName}
  {n : Nat} {xs : List Int} (l : Library.Ring.Live s n m) (rep : Library.Circular.Represents q n xs) :
  Logic.Indexed.heap γ m ∗ Library.Ring.fields s γ q ⊢ ⌜∃ b c u, Library.Ring.Ready s m q b c u⌝

Theseus.Library.Ring.expose {p : Program} {s : Library.Ring.Site} {m : Memory} {γ : Iris.GName} {n : Nat}
  {xs : List Int} {P : Logic.Assertion} {Q : Logic.Ensures} {state : State} {k : Code} {vs : Stack}
  (live : Library.Ring.Live s n m)
  (proof :
    ∀ {q : Library.Circular.Buffer Int} {b c u : Block},
      Library.Circular.Represents q n xs →
        Library.Ring.Ready s m q b c u →
          Logic.Indexed.Rule γ p state m iprop(Library.Ring.ownBuffer s γ q ∗ P) k vs Q) :
  Logic.Indexed.Rule γ p state m iprop(Library.Ring.representation s n γ xs ∗ P) k vs Q

Theseus.Library.Ring.push_bounds {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int}
  (rep : Library.Circular.Represents q n xs) : Library.Ring.last (Library.Ring.prepare q) < q.cells.length

Theseus.Library.Ring.push_budget {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int} (m : Memory)
  (rep : Library.Circular.Represents q n xs) :
  Library.Ring.Overload.cost q = Library.Ring.pushCost n xs ∧
    Library.Ring.Overload.events m q = Library.Ring.pushEvents m n xs

Theseus.Library.Ring.push_changes {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int} {n : Nat}
  {xs : List Int} {y : Int} {b c u z : Block} (rep : Library.Circular.Represents q n xs)
  (r : Library.Ring.Ready s m q b c u)
  (target : Logic.Indexed.Slot m (Library.Ring.Overload.target s q) z s.gen Ty.int Phase.live (Value.num y)) (x : Int) :
  Logic.Indexed.Changes m
    (Library.Method.padded (Library.Ring.Overload.stored s m q c u z x) (Library.Ring.Overload.cost q))
    (Library.Ring.pushCost n xs) (Library.Ring.pushWrites s n xs)

Theseus.Library.Ring.edit_update {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int} {γ : Iris.GName}
  {b c u : Block} (r : Library.Ring.Ready s m q b c u) :
  Logic.Indexed.heap γ m ∗ Library.Ring.fields s γ q ⊢
    |==> (Logic.Indexed.heap γ (Library.Ring.edit s m q c u) ∗ Library.Ring.fields s γ (Library.Ring.prepare q))

Theseus.Library.Ring.push_update {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int} {γ : Iris.GName}
  {y : Int} {b c u z : Block} (r : Library.Ring.Ready s m q b c u)
  (read : q.cells[Library.Ring.last (Library.Ring.prepare q)]? = some y)
  (target : Logic.Indexed.Slot m (Library.Ring.Overload.target s q) z s.gen Ty.int Phase.live (Value.num y)) (x : Int) :
  Logic.Indexed.heap γ m ∗ Library.Ring.ownBuffer s γ q ⊢
    |==>
      (Logic.Indexed.heap γ
          (Library.Method.padded (Library.Ring.Overload.stored s m q c u z x) (Library.Ring.Overload.cost q)) ∗
        Library.Ring.ownBuffer s γ (Library.Ring.Model.push q x))

Theseus.Library.Ring.push_spec {p : Program} (form : Library.Ring.Overload)
  (link : Header.Linked Library.Ring.library p) : Library.Ring.Push p Library.Ring.concrete form

Theseus.Library.Ring.Reached.path (p : Program) (n : Nat) (s : State) :
  Reaches p Policy.all s (Library.Ring.Reached.advanceState p n s)

Theseus.Library.Ring.Reached.element_tickets {γ : Iris.GName} (a : Addr) (g : Nat) (xs : List Int) :
  Logic.tickets γ (Library.Ring.Reached.elements a g xs) = Logic.Indexed.slice γ a g xs

Theseus.Library.Ring.Reached.Call.issue {form : Library.Ring.Overload} {q : Library.Circular.Buffer Int} {x : Int}
  {st : State} {γ : Iris.GName} {xs : List Int} (call : Library.Ring.Reached.Call form q x st)
  (rep : Library.Circular.Represents q q.capacity xs) :
  Logic.Indexed.heap γ { } ⊢
    |==>
      (Logic.Indexed.heap γ call.m ∗
        Library.Ring.representation call.site q.capacity γ xs ∗
          Logic.Indexed.integer γ call.d 0 x ∗
            Logic.Indexed.owner γ call.site.base.block Storage.auto Ty.int q.capacity)

Theseus.Library.Ring.Reached.Call.push {form : Library.Ring.Overload} {q : Library.Circular.Buffer Int} {x : Int}
  {st : State} {γ : Iris.GName} {p : Program} (call : Library.Ring.Reached.Call form q x st)
  (link : Header.Linked Library.Ring.library p) (xs : List Int) :
  Logic.Indexed.Rule γ p st call.m
    iprop(Library.Ring.representation call.site q.capacity γ xs ∗ Logic.Indexed.integer γ call.d 0 x) call.k []
    (Library.Ring.concrete.afterPush call.site q.capacity γ xs call.d 0 x call.m)

Theseus.Library.Ring.Reached.Call.verify {form : Library.Ring.Overload} {q : Library.Circular.Buffer Int} {x : Int}
  {st : State} {γ : Iris.GName} {xs : List Int} {p : Program} (call : Library.Ring.Reached.Call form q x st)
  (link : Header.Linked Library.Ring.library p) (rep : Library.Circular.Represents q q.capacity xs) {w : Logic.Word}
  {post : Logic.Post}
  (next :
    ∀ (out : Memory),
      Library.Ring.Live call.site q.capacity out →
        Logic.Indexed.Changes call.m out (Library.Ring.pushCost q.capacity xs)
            (Library.Ring.pushWrites call.site q.capacity xs) →
          Logic.Indexed.heap γ out ∗
              Library.Ring.representation call.site q.capacity γ (Library.Ring.Model.window q.capacity xs x) ∗
                Logic.Indexed.integer γ call.d 0 x ∗
                  Logic.Indexed.owner γ call.site.base.block Storage.auto Ty.int q.capacity ⊢
            Logic.wp p (State.live call.k [Value.unit] out) (w ++ Library.Ring.pushEvents call.m q.capacity xs) post) :
  Logic.Indexed.heap γ { } ⊢ Logic.wp p st w post

Theseus.Library.Ring.Reached.applied {p : Program} {form : Library.Ring.Overload} {q : Library.Circular.Buffer Int}
  {x : Int} {xs : List Int} {depth : Nat} (link : Header.Linked Library.Ring.library p)
  (rep : Library.Circular.Represents q q.capacity xs)
  (found :
    (Library.Ring.Reached.call? form q x (Library.Ring.Reached.advanceState p depth (initial p))).isSome = true) :
  Library.Ring.Reached.Applied p form q.capacity xs x (Library.Ring.Model.window q.capacity xs x)

Theseus.Library.Ring.Reached.window_push :
  Library.Ring.Reached.Applied Library.Ring.window Library.Ring.Overload.rvalue 3 [10, 20, 30] 40 [20, 30, 40]

Theseus.Library.Ring.Reached.weighted_push :
  Library.Ring.Reached.Applied Library.Ring.weighted Library.Ring.Overload.lvalue 4 [2, 3, 4, 5] 6 [3, 4, 5, 6]

Theseus.Library.Ring.Reached.reject_wrong_argument :
  (Library.Ring.Reached.call? Library.Ring.Overload.rvalue Theseus.Library.Ring.Reached.three✝ 41
        (Library.Ring.Reached.advanceState Library.Ring.window 921 (initial Library.Ring.window))).isSome =
    false
```

## Stable inventory on every intermediate step

```lean
Theseus.Logic.Stable.to {p : Program} {s t : State} (h : Logic.Stable p s t) : Logic.To p s t

Theseus.Logic.Stable.silent {p : Program} {s t u v : State} (h : Logic.Stable p s t)
  (path : Logic.Stable.Before p t s u) (before : u ≠ t) (go : Step p Policy.all u v) : AllocationTrace.observe u v = []

Theseus.Logic.SameInventory.silent {m out : Memory} {k rest : Code} {vs ws : Stack} (h : Logic.SameInventory m out) :
  AllocationTrace.observe (State.live k vs m) (State.live rest ws out) = []

Theseus.Logic.Indexed.Changes.inventory {m out : Memory} {n : Nat} {W : Nat → Prop}
  (h : Logic.Indexed.Changes m out n W) : Logic.SameInventory m out

Theseus.Logic.Stable.Eval.null_ne {p : Program} {i : Info} {m : Memory} {l r : Expr} {j : Nat}
  (guarded : m.blocks[0]? = some none) (ty : i.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary i "!=" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary i "!=" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary i "!=" true :: k) vs m])
  (left : Logic.Stable.Eval p l m (Value.ptr { block := j }) m)
  (right : Logic.Stable.Eval p r m (Value.ptr Addr.null) m) :
  Logic.Stable.Eval p (Expr.binary i "!=" l r) m (boolean (j != 0)) m

Theseus.Logic.Stable.eval_assign {p : Program} {i : Info} {m : Memory} {a : Addr} {v w : Value} {l r : Expr} {b : Block}
  {g : Nat} {t : Ty} (hr : Logic.Stable.Eval p r m v m) (hl : Logic.Stable.Eval p l m (Value.loc a) m)
  (h : Logic.Indexed.Slot m a b g t Phase.live w) :
  Logic.Stable.Eval p (Expr.binary i "=" l r) m (Value.loc a) (Logic.Indexed.put m a b v)

Theseus.Library.PointerLocal.stable_declare {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i : Info}
  {e : Expr} {cast : String} (room : m.blocks.size < 2 ^ 31) (nz : m.blocks.size ≠ 0)
  (read :
    Logic.Stable.Eval p (Expr.cast i cast e) (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t))
      (Value.ptr a) (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t))) :
  Logic.Stable.Exec p (Stmt.seq [Stmt.decl { id := id, ty := t.ptr } (Expr.cast i cast e)]) m.enter
    (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a))

Theseus.Library.PointerLocal.stable_leave {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {k : Code}
  {vs : Stack} :
  Logic.Stable p
    (State.live (Instr.leave :: k) vs (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)))
    (State.live k vs (Library.Method.padded m 1))

Theseus.Library.Method.stable_enter {p : Program} {m : Memory} {cls fn : String} {result : Ty} {a : Addr} {i : Info}
  {k : Code} {vs : Stack} {barrier : Bool} {code : Stmt} {order : List Nat} {args : Stack}
  (plain : isVirtual fn = false)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := [{ id := "this", ty := (Ty.record cls).ptr }], result := result, body := code,
          nonThrowing := barrier })
  (phase : dispatchPhase m (Value.loc a) k = Value.loc a) (ok : m.constantFloor = none)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (root : m.mostDerived (Value.ptr a) = Except.ok (Value.loc a))
  (check : m.checkCall (Value.loc a) = Except.ok ()) (className : m.recordName (Value.ptr a) = Except.ok cls)
  (hd : gather order args = ([Value.ptr a], vs)) :
  Logic.Stable p (State.live (Instr.invoke i fn order :: k) args m)
    (State.live (Instr.exec code :: Instr.endCall fn result :: if barrier = true then Instr.barrier :: k else k) vs
      (Library.Method.frame cls a Library.Method.Arg.none m))

Theseus.Library.Method.stable_leave {p : Program} {m : Memory} {cls : String} {a : Addr} {k : Code} {vs : Stack}
  {n : Nat} :
  Logic.Stable p
    (State.live (Instr.leave :: k) vs (Library.Method.padded (Library.Method.frame cls a Library.Method.Arg.none m) n))
    (State.live k vs (Library.Method.padded m (n + 1)))

Theseus.Library.IntList.reverse_stable {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc)
  (space : m.blocks.size + 2 + xs.length ≤ 2 ^ 31) :
  Logic.Stable p (State.live (Instr.invoke i Library.IntList.reverseName order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.IntList.reversed m s xs))

Theseus.Library.IntList.reverse_no_allocation {m : Memory} {s : Library.IntList.Site} {xs : List Library.IntList.Node}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack} {u v : State}
  (link : Header.Linked Library.IntList.library p) (h : Library.IntList.Ready m s xs) (g : Library.IntList.Guarded m)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc)
  (space : m.blocks.size + 2 + xs.length ≤ 2 ^ 31)
  (path :
    Logic.Stable.Before p (State.live k (Value.unit :: vs) (Library.IntList.reversed m s xs))
      (State.live (Instr.invoke i Library.IntList.reverseName order :: k) stack m) u)
  (before : u ≠ State.live k (Value.unit :: vs) (Library.IntList.reversed m s xs)) (go : Step p Policy.all u v) :
  AllocationTrace.observe u v = []

Theseus.Library.Method.Direct.transport {m out : Memory} {a : Addr} {b : Block} {cls : String}
  (h : Library.Method.Direct m a b cls) (same : out.blocks[a.block]? = m.blocks[a.block]?)
  (rt : out.constantFloor = none) : Library.Method.Direct out a b cls

Theseus.Library.Method.Direct.member {m : Memory} {a d : Addr} {b : Block} {cls id : String} {f : Member}
  (h : Library.Method.Direct m a b cls) (found : List.find? (fun x => x.id == id) b.fields = some f)
  (binding : f.binding = some d) : m.member (Value.loc a) id = Except.ok (Value.loc d)

Theseus.Library.Method.observe {m : Memory} {a : Addr} {b : Block} {cls fn : String} {p : Program}
  {arg : Library.Method.Arg} {result : Ty} {e : Expr} {v : Value} (h : Library.Method.Direct m a b cls)
  (ok : b.phase = Phase.live ∨ b.phase = Phase.destroying) (valid : Library.Method.Arg.valid m arg)
  (plain : isVirtual fn = false)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := { id := "this", ty := (Ty.record cls).ptr } :: arg.params, result := result,
          body := Stmt.seq [Stmt.block [Stmt.ret (some e)]], nonThrowing := true })
  (eval : Logic.Eval p e (Library.Method.body cls a arg m) v (Library.Method.body cls a arg m)) :
  Library.Method.Observation p m a fn arg v
```

## Vector growth, pointer storage and references

```lean
Theseus.Library.Mini.grow_bounds {n : Nat} (space : n < Library.Mini.limit) :
  n < Library.Mini.grow n ∧ Library.Mini.grow n ≤ Library.Mini.limit

Theseus.Library.Mini.grow_fits {n : Nat} (space : n < Library.Mini.limit) :
  Logic.Fits (2 * ↑n) ∧ Logic.Fits ↑(Library.Mini.grow n)

Theseus.Library.Mini.byte_bounds {cap : Nat} (legal : cap ≤ Library.Mini.limit) :
  cap < 2 ^ 32 ∧ 8 * cap < 2 ^ 63 ∧ ∀ (i : Nat), i ≤ cap → 8 * i ≤ 8 * cap ∧ 8 * i % 8 = 0

Theseus.Library.Mini.slots_length {xs : List Library.Mini.Item} {cap : Nat} (space : xs.length ≤ cap) :
  (Library.Mini.slots xs cap).length = cap

Theseus.Library.Mini.slots_live {xs : List Library.Mini.Item} {x : Library.Mini.Item} {i : Nat}
  (atIndex : xs[i]? = some x) (cap : Nat) : (Library.Mini.slots xs cap)[i]? = some x.loc

Theseus.Library.Mini.slots_spare {xs : List Library.Mini.Item} {i cap : Nat} (lo : xs.length ≤ i) (hi : i < cap) :
  (Library.Mini.slots xs cap)[i]? = some Addr.null

Theseus.Library.Mini.slots_push {xs : List Library.Mini.Item} {cap : Nat} (space : xs.length < cap)
  (x : Library.Mini.Item) : (Library.Mini.slots xs cap).set xs.length x.loc = Library.Mini.slots (xs ++ [x]) cap

Theseus.Library.Mini.slots_pop {xs : List Library.Mini.Item} {cap : Nat} (space : xs.length < cap)
  (x : Library.Mini.Item) : (Library.Mini.slots (xs ++ [x]) cap).set xs.length Addr.null = Library.Mini.slots xs cap

Theseus.Library.Mini.slots_nonnull {xs : List Library.Mini.Item} {i cap : Nat}
  (positive : ∀ (x : Library.Mini.Item), x ∈ xs → x.root ≠ 0) (hi : i < cap) :
  (Library.Mini.slots xs cap)[i]? ≠ some Addr.null ↔ i < xs.length

Theseus.Library.Mini.separated.distinct {xs : List Library.Mini.Item} (h : Library.Mini.separated xs) :
  (List.map Library.Mini.Item.root xs).Nodup

Theseus.Library.Mini.apart.invalidated {xs ys : List Library.Mini.Item} {x : Library.Mini.Item}
  (h : Library.Mini.apart xs ys) (borrow : x ∈ xs) : ¬x.loc ∈ List.map Library.Mini.Item.loc ys

Theseus.Library.Mini.allocate {m : Memory} {p : Program} {cap : Nat}
  (bound : Logic.Eval p (Library.Mini.Source.readVar "54:25" "d11") m (Value.num ↑cap) m)
  (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2 ^ 31)
  (legal : cap ≤ Library.Mini.limit) :
  Logic.Eval p Library.Mini.Source.newSlots m (Value.ptr (Library.Dynamic.addr m))
    (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty Library.Mini.trackedTy cap))

Theseus.Library.Mini.LiveTable.fresh {m : Memory} {cap : Nat} (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
  (pos : 0 < cap) (legal : cap ≤ Library.Mini.limit) :
  Library.Mini.LiveTable (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty Library.Mini.trackedTy cap))
    m.blocks.size (Library.Dynamic.PointerArray.empty Library.Mini.trackedTy cap) [] cap

Theseus.Library.Mini.LiveTable.endpoints {m : Memory} {j cap : Nat} {b : Block} {xs : List Library.Mini.Item}
  (h : Library.Mini.LiveTable m j b xs cap) :
  m.offset (Value.ptr { block := j }) ↑cap = Except.ok (Value.ptr { block := j, index := cap }) ∧
    m.load (Value.loc { block := j, index := cap }) = Except.error (Fault.ub "out-of-bounds access")

Theseus.Library.Mini.LiveTable.push {m : Memory} {j cap : Nat} {b : Block} {xs : List Library.Mini.Item}
  (h : Library.Mini.LiveTable m j b xs cap) (space : xs.length < cap) (x : Library.Mini.Item) :
  Library.Mini.LiveTable (Logic.Indexed.put m { block := j, index := xs.length } b (Value.ptr x.loc)) j
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := b.cells.insert xs.length (Value.ptr x.loc),
      scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
      destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
      arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
      zeroed := b.zeroed }
    (xs ++ [x]) cap

Theseus.Library.Mini.LiveTable.pop {m : Memory} {j cap : Nat} {b : Block} {x : Library.Mini.Item}
  {xs : List Library.Mini.Item} (h : Library.Mini.LiveTable m j b (xs ++ [x]) cap) :
  Library.Mini.LiveTable (Logic.Indexed.put m { block := j, index := xs.length } b (Value.ptr Addr.null)) j
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := b.cells.insert xs.length (Value.ptr Addr.null),
      scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
      destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
      arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
      zeroed := b.zeroed }
    xs cap

Theseus.Library.Mini.LiveTable.deallocate {m : Memory} {p : Program} {j cap : Nat} {b : Block}
  (h : Library.Mini.LiveTable m j b [] cap) (pos arg : String)
  (ptr : Logic.Eval p (Library.Mini.Source.load arg Library.Mini.Source.data) m (Value.ptr { block := j }) m) :
  Logic.Eval p (Library.Mini.Source.freeSlots pos arg) m Value.unit (Library.Dynamic.released m j)

Theseus.Library.Mini.Backing.transport {m out : Memory} {j cap : Nat} {xs : List Library.Mini.Item}
  (h : Library.Mini.Backing m j xs cap) (same : out.blocks[j]? = m.blocks[j]?) (rt : out.constantFloor = none) :
  Library.Mini.Backing out j xs cap

Theseus.Library.Mini.Backing.space {m : Memory} {j cap : Nat} {xs : List Library.Mini.Item}
  (h : Library.Mini.Backing m j xs cap) : xs.length ≤ cap ∧ cap ≤ Library.Mini.limit

Theseus.Library.Mini.Backing.at_result {m : Memory} {p : Program} {j i cap : Nat} {x : Library.Mini.Item}
  {xs : List Library.Mini.Item} (h : Library.Mini.Backing m j xs cap) (atIndex : xs[i]? = some x)
  (base : Logic.Eval p (Library.Mini.Source.load "106:53" Library.Mini.Source.data) m (Value.ptr { block := j }) m)
  (idx : Logic.Eval p (Library.Mini.Source.readVar "106:58" "d25") m (Value.num ↑i) m)
  (active : m.designate (Value.ptr x.loc) = Except.ok (Value.loc x.loc)) :
  Logic.Eval p Library.Mini.Source.atResult m (Value.loc x.loc) m

Theseus.Library.Mini.storage.split {γ : Iris.GName} {j cap : Nat} {xs : List Library.Mini.Item} (pos : 0 < cap) :
  Library.Mini.storage γ j xs cap ⊢
    Logic.Indexed.owner γ j (Storage.dynamic true) Library.Mini.ptrTy cap ∗
      Library.Mini.occupied γ j xs ∗ Library.Mini.spare γ j xs.length cap

Theseus.Library.Mini.storage.join {γ : Iris.GName} {j cap : Nat} {xs : List Library.Mini.Item} (pos : 0 < cap) :
  Logic.Indexed.owner γ j (Storage.dynamic true) Library.Mini.ptrTy cap ∗
      Library.Mini.occupied γ j xs ∗ Library.Mini.spare γ j xs.length cap ⊢
    Library.Mini.storage γ j xs cap

Theseus.Library.Mini.storage.issue {γ : Iris.GName} {m : Memory} {cap : Nat} (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (pos : 0 < cap) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ
          (Library.Dynamic.install m (Library.Dynamic.PointerArray.empty Library.Mini.trackedTy cap)) ∗
        Library.Mini.storage γ m.blocks.size [] cap)

Theseus.Library.Mini.storage.push {γ : Iris.GName} {m : Memory} {j cap : Nat} {b : Block} {xs : List Library.Mini.Item}
  (space : xs.length < cap)
  (old :
    Logic.Indexed.Slot m { block := j, index := xs.length } b 0 Library.Mini.ptrTy Phase.live (Value.ptr Addr.null))
  (x : Library.Mini.Item) :
  Logic.Indexed.heap γ m ∗ Library.Mini.storage γ j xs cap ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.put m { block := j, index := xs.length } b (Value.ptr x.loc)) ∗
        Library.Mini.storage γ j (xs ++ [x]) cap)

Theseus.Library.Mini.storage.pop {γ : Iris.GName} {m : Memory} {j cap : Nat} {b : Block} {x : Library.Mini.Item}
  {xs : List Library.Mini.Item} (space : xs.length < cap)
  (old : Logic.Indexed.Slot m { block := j, index := xs.length } b 0 Library.Mini.ptrTy Phase.live (Value.ptr x.loc)) :
  Logic.Indexed.heap γ m ∗ Library.Mini.storage γ j (xs ++ [x]) cap ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.put m { block := j, index := xs.length } b (Value.ptr Addr.null)) ∗
        Library.Mini.storage γ j xs cap)

Theseus.Library.Mini.acquire {γ : Iris.GName} {m : Memory} {p : Program} {cap : Nat}
  (bound : Logic.Eval p (Library.Mini.Source.readVar "54:25" "d11") m (Value.num ↑cap) m)
  (scope : Library.Dynamic.Scoped m) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
  (room : m.blocks.size < 2 ^ 31) (pos : 0 < cap) (legal : cap ≤ Library.Mini.limit) :
  Logic.Indexed.Expression γ p Library.Mini.Source.newSlots m iprop(emp) (Library.Mini.acquired γ m cap)

Theseus.Library.Mini.LiveTable.release {γ : Iris.GName} {m : Memory} {p : Program} {j cap : Nat} {b : Block}
  (h : Library.Mini.LiveTable m j b [] cap) (rt : m.constantFloor = none) (pos arg : String)
  (ptr : Logic.Eval p (Library.Mini.Source.load arg Library.Mini.Source.data) m (Value.ptr { block := j }) m) :
  Logic.Indexed.Expression γ p (Library.Mini.Source.freeSlots pos arg) m (Library.Mini.storage γ j [] cap)
    (Library.Dynamic.freed m j)

Theseus.Library.Mini.release_zero {γ : Iris.GName} {m : Memory} {p : Program} (pos arg : String)
  (ptr : Logic.Eval p (Library.Mini.Source.load arg Library.Mini.Source.data) m (Value.ptr Addr.null) m) :
  Logic.Indexed.Expression γ p (Library.Mini.Source.freeSlots pos arg) m (Library.Mini.storage γ 0 [] 0)
    fun exit out events => iprop(⌜exit = Logic.Exit.value Value.unit ∧ out = m ∧ events = []⌝)

Theseus.Library.Mini.State.Borrow.within {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} (h : q.Borrow i x) :
  i < q.size

Theseus.Library.Mini.State.Borrow.mem {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} (h : q.Borrow i x) :
  x ∈ q.items

Theseus.Library.Mini.State.Borrow.read {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} (h : q.Borrow i x) :
  q.contents[i]? = some x.value

Theseus.Library.Mini.State.Borrow.append {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} (h : q.Borrow i x)
  (y : Library.Mini.Item) : { plan := q.plan, table := q.table, items := q.items ++ [y], cap := q.cap }.Borrow i x

Theseus.Library.Mini.State.Borrow.expired {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item}
  {next : Library.Mini.State} (h : q.Borrow i x) (disjoint : Library.Mini.apart q.items next.items) (j : Nat)
  (y : Library.Mini.Item) : next.Borrow j y → y.loc ≠ x.loc

Theseus.Library.Mini.State.empty_legal (p : Library.Mini.Plan) : (Library.Mini.State.empty p).Legal

Theseus.Library.Mini.Field.slot {m : Memory} {j root offset : Nat} {t : Ty} {v : Value}
  (h : Library.Mini.Field m j root offset t)
  (ok : Logic.Indexed.Valid m (Logic.cellKey { block := j }) (Logic.Entry.cell 0 t Phase.live v)) :
  Logic.Indexed.Slot m { block := j } (Library.OneField.member root offset t v) 0 t Phase.live v

Theseus.Library.Mini.PlanLayout.transport {m out : Memory} {r : Library.Mini.Plan} (l : Library.Mini.PlanLayout m r)
  (keep : ∀ (j : Nat), r.owns j → Library.Mini.Kept m out j) (rt : out.constantFloor = none) :
  Library.Mini.PlanLayout out r

Theseus.Library.Mini.VectorLayout.transport {m out : Memory} {s : Library.Mini.Site} {phase : Phase}
  (l : Library.Mini.VectorLayout m s phase) (keep : ∀ (j : Nat), s.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.VectorLayout out s phase

Theseus.Library.Mini.ItemLayout.transport {m out : Memory} {x : Library.Mini.Item} {phase : Phase}
  (l : Library.Mini.ItemLayout m x phase) (keep : ∀ (j : Nat), x.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.ItemLayout out x phase

Theseus.Library.Mini.Layout.transport {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (l : Library.Mini.Layout m s q phase) (keep : ∀ (j : Nat), q.owns s j ∨ q.plan.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.Layout out s q phase

Theseus.Library.Mini.Layout.extend {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (l : Library.Mini.Layout m s q phase) (keep : ∀ (j : Nat), Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.Layout out s q phase
```

## Failure counters and tracked object permissions

```lean
Theseus.Library.Mini.Budget.initial_legal : Library.Mini.Budget.initial.Legal

Theseus.Library.Mini.Budget.Legal.left_fits {b : Library.Mini.Budget} (ok : b.Legal) (c : Library.Mini.Charge) :
  Logic.Fits (b.left c)

Theseus.Library.Mini.Budget.Legal.spend {b : Library.Mini.Budget} (ok : b.Legal) (c : Library.Mini.Charge) :
  (b.spend c).Legal

Theseus.Library.Mini.Budget.Legal.record {b : Library.Mini.Budget} (ok : b.Legal) : b.record.Legal

Theseus.Library.Mini.Budget.disabled {b : Library.Mini.Budget} {c : Library.Mini.Charge} (h : b.left c < 0) :
  b.spend c = b

Theseus.Library.Mini.Budget.remaining {b : Library.Mini.Budget} {c : Library.Mini.Charge} (h : 0 < b.left c) :
  (b.spend c).left c = b.left c - 1

Theseus.Library.Mini.Budget.untouched {c : Library.Mini.Charge} (b : Library.Mini.Budget) :
  (b.spend Library.Mini.Charge.allocation).copies = b.copies ∧
    (b.spend Library.Mini.Charge.copy).allocations = b.allocations ∧ (b.spend c).destroyed = b.destroyed

Theseus.Library.Mini.Budget.until_failure {b : Library.Mini.Budget} {c : Library.Mini.Charge} {n : Nat}
  (h : b.left c = ↑n) : ∃ out, Library.Mini.Budget.Successes c b n out ∧ out.left c = 0

Theseus.Library.Mini.Budget.disabled_success {b : Library.Mini.Budget} {c : Library.Mini.Charge} (h : b.left c < 0)
  (n : Nat) : Library.Mini.Budget.Successes c b n b

Theseus.Library.Mini.Budget.no_extra {b : Library.Mini.Budget} {c : Library.Mini.Charge} {n : Nat}
  {out : Library.Mini.Budget} (h : Library.Mini.Budget.Successes c b n out) (finite : 0 ≤ b.left c) :
  out.left c = b.left c - ↑n ∧ 0 ≤ out.left c

Theseus.Library.Mini.PlanAt.transport {m out : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt m q b) (keep : ∀ (j : Nat), q.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.PlanAt out q b

Theseus.Library.Mini.budget.read {γ : Iris.GName} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (l : Library.Mini.PlanLayout m q) : Logic.Indexed.heap γ m ∗ Library.Mini.budget γ q b ⊢ ⌜Library.Mini.PlanAt m q b⌝

Theseus.Library.Mini.planBatch.valid {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {k : Logic.Key}
  {e : Logic.Entry} (h : Library.Mini.PlanAt m q b) (mem : (k, e) ∈ Library.Mini.planBatch q b) :
  Logic.Indexed.Valid m k e

Theseus.Library.Mini.planBatch.unique (q : Library.Mini.Plan) (b : Library.Mini.Budget) :
  (List.map Prod.fst (Library.Mini.planBatch q b)).Nodup

Theseus.Library.Mini.planBatch.member {q : Library.Mini.Plan} {b : Library.Mini.Budget} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Mini.planBatch q b)) : q.owns k.fst

Theseus.Library.Mini.planBatch.covers {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt m q b) : Logic.Indexed.Covers m (Library.Mini.planBatch q b) q.owns

Theseus.Library.Mini.budget.exchange {γ : Iris.GName} {m out : Memory} {q : Library.Mini.Plan}
  {b next : Library.Mini.Budget} (before : Library.Mini.PlanAt m q b) (after : Library.Mini.PlanAt out q next)
  (other : ∀ (j : Nat), ¬q.owns j → Library.Mini.Kept m out j) :
  Logic.Indexed.heap γ m ∗ Library.Mini.budget γ q b ⊢ |==> (Logic.Indexed.heap γ out ∗ Library.Mini.budget γ q next)

Theseus.Library.Mini.ItemAt.transport {m out : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {phase : Phase}
  (h : Library.Mini.ItemAt m r x phase) (keep : ∀ (j : Nat), x.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.ItemAt out r x phase

Theseus.Library.Mini.item.read {γ : Iris.GName} {m : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item}
  {phase : Phase} (l : Library.Mini.ItemLayout m x phase) :
  Logic.Indexed.heap γ m ∗ Library.Mini.item γ r x ⊢ ⌜Library.Mini.ItemAt m r x phase⌝

Theseus.Library.Mini.itemBatch.valid {m : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {phase : Phase}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Mini.ItemAt m r x phase) (mem : (k, e) ∈ Library.Mini.itemBatch r x) :
  Logic.Indexed.Valid m k e

Theseus.Library.Mini.itemBatch.unique (r : Library.Mini.Plan) (x : Library.Mini.Item) :
  (List.map Prod.fst (Library.Mini.itemBatch r x)).Nodup

Theseus.Library.Mini.itemBatch.member {r : Library.Mini.Plan} {x : Library.Mini.Item} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Mini.itemBatch r x)) : x.owns k.fst

Theseus.Library.Mini.itemBatch.covers {m : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {phase : Phase}
  (h : Library.Mini.ItemAt m r x phase) : Logic.Indexed.Covers m (Library.Mini.itemBatch r x) x.owns
```

## Search linkage and reachability

```lean
Theseus.Library.Search.linkPointer : Header.Linked Library.Search.library Library.Search.pointer

Theseus.Library.Search.linkCursor : Header.Linked Library.Search.library Library.Search.cursor

Theseus.Library.Search.witnessPointer : OutcomeOf Library.Search.pointer (Outcome.normal 1)

Theseus.Library.Search.witnessCursor : OutcomeOf Library.Search.cursor (Outcome.normal 2)
```

## Ring removal and reached applications

```lean
Theseus.Library.Ring.pop_front {p : Program} {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int}
  {b c u f z : Block} {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {x : Int}
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Ready s m q b c u)
  (hf : Library.Ring.Counts.binding b Library.Ring.popperId s.popper)
  (h : Library.Ring.Receiver m s.popper f Library.Ring.popperName) (direct : f.arraySite = none)
  (cell : Logic.Indexed.Slot m (Library.Ring.Pop.head s q) z s.gen Ty.int Phase.live (Value.num x))
  (bound : q.head < q.capacity) (positive : 0 < q.count) (valid : q.count ≤ q.capacity) (limit : q.capacity ≤ 2 ^ 32)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 12 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.popFrontName order :: k) stack m)
    (State.live k (Value.num x :: vs) (Library.Method.padded (Library.Ring.Pop.updated s q m c u) 12))
    (Library.Ring.Pop.events m)

Theseus.Library.Ring.expose_single {s : Library.Ring.Site} {p : Program} {m : Memory} {γ : Iris.GName} {n : Nat}
  {xs : List Int} {Q : Logic.Ensures} {state : State} {k : Code} {vs : Stack} (live : Library.Ring.Live s n m)
  (proof :
    ∀ {q : Library.Circular.Buffer Int} {b c u : Block},
      Library.Circular.Represents q n xs →
        Library.Ring.Ready s m q b c u → Logic.Indexed.Rule γ p state m (Library.Ring.ownBuffer s γ q) k vs Q) :
  Logic.Indexed.Rule γ p state m (Library.Ring.representation s n γ xs) k vs Q

Theseus.Library.Ring.pop_changes {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int} {b c u : Block}
  (r : Library.Ring.Ready s m q b c u) :
  Logic.Indexed.Changes m (Library.Method.padded (Library.Ring.Pop.updated s q m c u) 12) 12 (Library.Ring.popWrites s)

Theseus.Library.Ring.pop_update {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int} {γ : Iris.GName}
  {b c u : Block} (r : Library.Ring.Ready s m q b c u) :
  Logic.Indexed.heap γ m ∗ Library.Ring.ownBuffer s γ q ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Method.padded (Library.Ring.Pop.updated s q m c u) 12) ∗
        Library.Ring.ownBuffer s γ q.advance)

Theseus.Library.Ring.pop_spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Remove p Library.Ring.concrete

Theseus.Library.Ring.Reached.issue_state {q : Library.Circular.Buffer Int} {γ : Iris.GName} {xs : List Int}
  {s : Library.Ring.Site} {m : Memory} (rep : Library.Circular.Represents q q.capacity xs)
  (unique : (List.map Prod.fst (Library.Ring.Reached.stateBatch s q)).Nodup)
  (held : (Logic.Indexed.checkBatch m (Library.Ring.Reached.stateBatch s q)).isSome = true) :
  Logic.Indexed.heap γ { } ⊢
    |==>
      (Logic.Indexed.heap γ m ∗
        Library.Ring.representation s q.capacity γ xs ∗
          Logic.Indexed.owner γ s.base.block Storage.auto Ty.int q.capacity)

Theseus.Library.Ring.Reached.Removal.pop {q : Library.Circular.Buffer Int} {st : State} {γ : Iris.GName} {p : Program}
  (call : Library.Ring.Reached.Removal q st) (link : Header.Linked Library.Ring.library p) (x : Int) (xs : List Int) :
  Logic.Indexed.Rule γ p st call.m (Library.Ring.representation call.site q.capacity γ (x :: xs)) call.k []
    (Library.Ring.concrete.afterPop call.site q.capacity γ x xs call.m)

Theseus.Library.Ring.Reached.removed {q : Library.Circular.Buffer Int} {x : Int} {xs : List Int} {p : Program}
  {depth : Nat} (link : Header.Linked Library.Ring.library p) (rep : Library.Circular.Represents q q.capacity (x :: xs))
  (found : (Library.Ring.Reached.removal? q (Library.Ring.Reached.advanceState p depth (initial p))).isSome = true) :
  Library.Ring.Reached.Removed p q.capacity x xs

Theseus.Library.Ring.Reached.window_pop_first : Library.Ring.Reached.Removed Library.Ring.window 3 20 [30, 40]

Theseus.Library.Ring.Reached.window_pop_second : Library.Ring.Reached.Removed Library.Ring.window 3 30 [40]

Theseus.Library.Ring.Reached.window_pop_last : Library.Ring.Reached.Removed Library.Ring.window 3 40 []
```

## Compound assignment and controlled failures

```lean
Theseus.Logic.Indexed.eval_compound {p : Program} {m mid out : Memory} {i : Info} {l r : Expr} {op : String}
  {v w z : Value} {a : Addr} {b : Block} {t : Ty} {g : Nat} (form : op = "-=" ∨ op = "+=")
  (rhs : Logic.Eval p r m v mid) (lhs : Logic.Eval p l mid (Value.loc a) out)
  (slot : Logic.Indexed.Slot out a b g t Phase.live w) (readable : w ≠ Value.uninit)
  (result : binaryValue out i.ty (op.dropEnd 1).copy w v = Except.ok z) :
  Logic.Eval p (Expr.binary i op l r) m (Value.loc a) (Logic.Indexed.put out a b z)

Theseus.Logic.Indexed.eval_subtract {p : Program} {m mid out : Memory} {i : Info} {l r : Expr} {a : Addr} {b : Block}
  {g : Nat} {x y : Int} (ty : i.ty = Ty.int) (rhs : Logic.Eval p r m (Value.num y) mid)
  (lhs : Logic.Eval p l mid (Value.loc a) out) (slot : Logic.Indexed.Slot out a b g Ty.int Phase.live (Value.num x))
  (fits : Logic.Fits (x - y)) :
  Logic.Eval p (Expr.binary i "-=" l r) m (Value.loc a) (Logic.Indexed.put out a b (Value.num (x - y)))

Theseus.Logic.Indexed.eval_increase {p : Program} {m mid out : Memory} {i : Info} {l r : Expr} {a : Addr} {b : Block}
  {g : Nat} {x y : Int} (ty : i.ty = Ty.int) (rhs : Logic.Eval p r m (Value.num y) mid)
  (lhs : Logic.Eval p l mid (Value.loc a) out) (slot : Logic.Indexed.Slot out a b g Ty.int Phase.live (Value.num x))
  (fits : Logic.Fits (x + y)) :
  Logic.Eval p (Expr.binary i "+=" l r) m (Value.loc a) (Logic.Indexed.put out a b (Value.num (x + y)))

Theseus.Library.Mini.PlanAt.build {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (root : Library.Method.Direct m q.loc q.header Library.Mini.planCls)
  (a :
    Logic.Indexed.Slot m q.allocations (Library.OneField.member q.root 0 Ty.int (Value.num b.allocations)) 0 Ty.int
      Phase.live (Value.num b.allocations))
  (c :
    Logic.Indexed.Slot m q.copies (Library.OneField.member q.root 4 Ty.int (Value.num b.copies)) 0 Ty.int Phase.live
      (Value.num b.copies))
  (d :
    Logic.Indexed.Slot m q.destroyed (Library.OneField.member q.root 8 Ty.int (Value.num b.destroyed)) 0 Ty.int
      Phase.live (Value.num b.destroyed)) :
  Library.Mini.PlanAt m q b

Theseus.Library.Mini.PlanAt.padded {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt m q b) {n : Nat} : Library.Mini.PlanAt (Library.Method.padded m n) q b

Theseus.Library.Mini.Charge.slot {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) :
  Logic.Indexed.Slot m (c.address q) (c.cell q b) 0 Ty.int Phase.live (Value.num (b.left c))

Theseus.Library.Mini.Charge.location {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {p : Program}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) (s : String) :
  Logic.Eval p (Library.Mini.Source.field s c.param Library.Mini.planTy) (Library.Mini.Charge.localPlan m q)
    (Value.loc (c.address q)) (Library.Mini.Charge.localPlan m q)

Theseus.Library.Mini.Charge.read {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {p : Program}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) (s : String) :
  Logic.Eval p (Library.Mini.Source.load s c.param Library.Mini.planTy) (Library.Mini.Charge.localPlan m q)
    (Value.num (b.left c)) (Library.Mini.Charge.localPlan m q)

Theseus.Library.Mini.Charge.zeroTest {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {p : Program}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) :
  Logic.Eval p (c.test "==" c.pos.test c.pos.zero) (Library.Mini.Charge.localPlan m q) (boolean (b.left c == 0))
    (Library.Mini.Charge.localPlan m q)

Theseus.Library.Mini.Charge.positiveTest {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {p : Program}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) :
  Logic.Eval p (c.test ">" c.pos.positive c.pos.rhs) (Library.Mini.Charge.localPlan m q)
    (boolean (decide (b.left c > 0))) (Library.Mini.Charge.localPlan m q)

Theseus.Library.Mini.Charge.written {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) (pos : 0 < b.left c) :
  Library.Mini.PlanAt (c.write m q b) q (b.spend c)

Theseus.Library.Mini.Charge.decrement {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget} {p : Program}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) (ok : b.Legal) (pos : 0 < b.left c) :
  Logic.Exec p c.reduce (Library.Mini.Charge.localPlan m q) (Library.Mini.Charge.localPlan (c.write m q b) q)

Theseus.Library.Mini.select {p : Program} {m : Memory} {vs : Stack} {k : Code} {yes no : Stmt} {e : Expr} {test : Bool}
  (read : Logic.Eval p e m (boolean test) m) :
  Logic.To p (State.live (Instr.exec (Stmt.branch e yes no) :: k) vs m)
    (State.live (Instr.exec (if test = true then yes else no) :: k) vs m)

Theseus.Library.Mini.Charge.update {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) :
  Library.Mini.PlanAt (c.updated m q b) q (b.spend c) ∧ Logic.Indexed.Changes m (c.updated m q b) 0 q.owns

Theseus.Library.Mini.Charge.enter {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (c : Library.Mini.Charge)
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.PlanAt m q b)
  (hd : gather order stack = ([Value.ptr q.loc], vs)) (dispatch : dispatchPhase m (Value.loc q.loc) k = Value.loc q.loc)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i c.name order :: k) stack m)
    (State.live
      (Instr.exec (if (b.left c == 0) = true then c.failure else Stmt.skip) ::
        Instr.exec c.spend :: Instr.leave :: Instr.endCall c.name Ty.void :: k)
      vs (Library.Mini.Charge.localPlan m q))

Theseus.Library.Mini.Charge.exec_spend {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (c : Library.Mini.Charge) (h : Library.Mini.PlanAt m q b) (ok : b.Legal) :
  Logic.Exec p c.spend (Library.Mini.Charge.localPlan m q) (Library.Mini.Charge.localPlan (c.updated m q b) q)

Theseus.Library.Mini.Charge.success {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (c : Library.Mini.Charge)
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.PlanAt m q b) (ok : b.Legal)
  (available : b.left c ≠ 0) (hd : gather order stack = ([Value.ptr q.loc], vs))
  (dispatch : dispatchPhase m (Value.loc q.loc) k = Value.loc q.loc) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i c.name order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.Method.padded (c.updated m q b) 1))

Theseus.Library.Mini.Charge.leave_exception {m : Memory} {name : String} {d : Addr} {a : Block} :
  (Library.Dynamic.install (Library.Method.frame name d Library.Method.Arg.none m) a).leave =
    Library.Dynamic.install (Library.Method.padded m 1) a

Theseus.Library.Mini.Charge.exception {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (c : Library.Mini.Charge)
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.PlanAt m q b) (zero : b.left c = 0)
  (hd : gather order stack = ([Value.ptr q.loc], vs)) (dispatch : dispatchPhase m (Value.loc q.loc) k = Value.loc q.loc)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) (safe : escapesCleanup (Library.Catch.object (m.blocks.size + 1)) k = false) :
  Logic.To p (State.live (Instr.invoke i c.name order :: k) stack m)
    (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 1)) :: k) vs
      (Library.Dynamic.install (Library.Method.padded m 1) (Library.Dynamic.Rollback.errorBlock c.code)))

Theseus.Library.Mini.concretePlan.exclusive {γ : Iris.GName} {r : Library.Mini.Plan} {b c : Library.Mini.Budget} :
  Library.Mini.concretePlan.own γ r b ∗ Library.Mini.concretePlan.own γ r c ⊢ False

Theseus.Library.Mini.Source.planCtor_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.Source.planCtorName) p.funcs = some Library.Mini.Source.planCtor

Theseus.Library.Mini.Charge.definition (c : Library.Mini.Charge) {p : Program}
  (link : Header.Linked Library.Mini.library p) : List.find? (fun x => x.name == c.name) p.funcs = some c.method

Theseus.Library.Mini.charge_rule {p : Program} (link : Header.Linked Library.Mini.library p) (c : Library.Mini.Charge) :
  Library.Mini.Charge.Call p Library.Mini.concretePlan c
```

## Vector resources and borrowed access

```lean
Theseus.Library.Dynamic.PointerArray.entries.iff {γ : Iris.GName} {j first : Nat} {t : Ty} {xs : List Addr} :
  Logic.tickets γ (Library.Dynamic.PointerArray.entries j first t xs) ⊣⊢
    Library.Dynamic.PointerArray.cells γ { block := j, index := first } t xs

Theseus.Library.Dynamic.PointerArray.entries.mem {j first : Nat} {t : Ty} {xs : List Addr} {k : Logic.Key}
  {e : Logic.Entry} :
  (k, e) ∈ Library.Dynamic.PointerArray.entries j first t xs ↔
    ∃ i a,
      xs[i]? = some a ∧
        k = Logic.cellKey { block := j, index := first + i } ∧ e = Logic.Entry.cell 0 t.ptr Phase.live (Value.ptr a)

Theseus.Library.Dynamic.PointerArray.entries.key {j first : Nat} {t : Ty} {xs : List Addr} {k : Logic.Key} :
  k ∈ List.map Prod.fst (Library.Dynamic.PointerArray.entries j first t xs) ↔
    ∃ i, i < xs.length ∧ k = Logic.cellKey { block := j, index := first + i }

Theseus.Library.Dynamic.PointerArray.entries.unique (j first : Nat) (t : Ty) (xs : List Addr) :
  (List.map Prod.fst (Library.Dynamic.PointerArray.entries j first t xs)).Nodup

Theseus.Library.Dynamic.PointerArray.batch.key {j : Nat} {t : Ty} {xs : List Addr} {k : Logic.Key} :
  k ∈ List.map Prod.fst (Library.Dynamic.PointerArray.batch j t xs) ↔
    k = Logic.ownerKey j ∨ ∃ i, i < xs.length ∧ k = Logic.cellKey { block := j, index := i }

Theseus.Library.Dynamic.PointerArray.batch.member {j : Nat} {t : Ty} {xs : List Addr} {k : Logic.Key}
  (h : k ∈ List.map Prod.fst (Library.Dynamic.PointerArray.batch j t xs)) : k.fst = j

Theseus.Library.Dynamic.PointerArray.batch.unique (j : Nat) (t : Ty) (xs : List Addr) :
  (List.map Prod.fst (Library.Dynamic.PointerArray.batch j t xs)).Nodup

Theseus.Library.Dynamic.PointerArray.batch.covers {m : Memory} {j : Nat} {t : Ty} {xs : List Addr} {b : Block}
  (h : Library.Dynamic.PointerArray.Table m j t b xs) :
  Logic.Indexed.Covers m (Library.Dynamic.PointerArray.batch j t xs) fun n => j = n

Theseus.Library.Dynamic.PointerArray.batch.valid {m : Memory} {j : Nat} {t : Ty} {xs : List Addr} {k : Logic.Key}
  {e : Logic.Entry} {b : Block} (h : Library.Dynamic.PointerArray.Table m j t b xs)
  (mem : (k, e) ∈ Library.Dynamic.PointerArray.batch j t xs) : Logic.Indexed.Valid m k e

Theseus.Library.Dynamic.PointerArray.batch.read {m : Memory} {j : Nat} {t : Ty} {xs : List Addr}
  (simple : Library.Dynamic.Simple m j)
  (ok :
    ∀ (k : Logic.Key) (e : Logic.Entry),
      (k, e) ∈ Library.Dynamic.PointerArray.batch j t xs → Logic.Indexed.Valid m k e) :
  ∃ b, Library.Dynamic.PointerArray.Table m j t b xs

Theseus.Library.Mini.tableBatch.iff {q : Library.Mini.State} {γ : Iris.GName} (h : q.Legal) :
  Logic.tickets γ (Library.Mini.tableBatch q) ⊣⊢ Library.Mini.storage γ q.table q.items q.cap

Theseus.Library.Mini.tableBatch.member {q : Library.Mini.State} {k : Logic.Key}
  (h : k ∈ List.map Prod.fst (Library.Mini.tableBatch q)) : q.hasTable k.fst

Theseus.Library.Mini.tableBatch.unique (q : Library.Mini.State) : (List.map Prod.fst (Library.Mini.tableBatch q)).Nodup

Theseus.Library.Mini.tableBatch.read {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (l : Library.Mini.Layout m s q phase)
  (ok : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ Library.Mini.tableBatch q → Logic.Indexed.Valid m k e) :
  Library.Mini.Backing m q.table q.items q.cap

Theseus.Library.Mini.tableBatch.valid {m : Memory} {q : Library.Mini.State} {k : Logic.Key} {e : Logic.Entry}
  (h : Library.Mini.Backing m q.table q.items q.cap) (mem : (k, e) ∈ Library.Mini.tableBatch q) :
  Logic.Indexed.Valid m k e

Theseus.Library.Mini.tableBatch.covers {m : Memory} {q : Library.Mini.State}
  (h : Library.Mini.Backing m q.table q.items q.cap) : Logic.Indexed.Covers m (Library.Mini.tableBatch q) q.hasTable

Theseus.Library.Mini.VectorAt.transport {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {phase : Phase} (h : Library.Mini.VectorAt m s q phase) (keep : ∀ (j : Nat), s.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.VectorAt out s q phase

Theseus.Library.Mini.vectorBatch.read {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (l : Library.Mini.VectorLayout m s phase)
  (ok : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ Library.Mini.vectorBatch s q → Logic.Indexed.Valid m k e) :
  Library.Mini.VectorAt m s q phase

Theseus.Library.Mini.vectorBatch.valid {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Mini.VectorAt m s q phase)
  (mem : (k, e) ∈ Library.Mini.vectorBatch s q) : Logic.Indexed.Valid m k e

Theseus.Library.Mini.vectorBatch.unique (s : Library.Mini.Site) (q : Library.Mini.State) :
  (List.map Prod.fst (Library.Mini.vectorBatch s q)).Nodup

Theseus.Library.Mini.vectorBatch.member {s : Library.Mini.Site} {q : Library.Mini.State} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Mini.vectorBatch s q)) : s.owns k.fst

Theseus.Library.Mini.vectorBatch.covers {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.VectorLayout m s phase) : Logic.Indexed.Covers m (Library.Mini.vectorBatch s q) s.owns

Theseus.Library.Mini.itemsBatch.member {r : Library.Mini.Plan} {xs : List Library.Mini.Item} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Mini.itemsBatch r xs)) : Library.Mini.inside xs k.fst

Theseus.Library.Mini.itemsBatch.unique {r : Library.Mini.Plan} {xs : List Library.Mini.Item}
  (sep : Library.Mini.separated xs) : (List.map Prod.fst (Library.Mini.itemsBatch r xs)).Nodup

Theseus.Library.Mini.itemsBatch.covers {m : Memory} {r : Library.Mini.Plan} {xs : List Library.Mini.Item}
  (h : ∀ (x : Library.Mini.Item), x ∈ xs → Library.Mini.ItemAt m r x) :
  Logic.Indexed.Covers m (Library.Mini.itemsBatch r xs) (Library.Mini.inside xs)

Theseus.Library.Mini.resources.member {s : Library.Mini.Site} {q : Library.Mini.State} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Mini.resources s q)) : q.owns s k.fst

Theseus.Library.Mini.resources.unique {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (l : Library.Mini.Layout m s q phase) : (List.map Prod.fst (Library.Mini.resources s q)).Nodup

Theseus.Library.Mini.resources.covers {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.Ready m s q phase) : Logic.Indexed.Covers m (Library.Mini.resources s q) (q.owns s)

Theseus.Library.Mini.resources.valid {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Mini.Ready m s q phase) (mem : (k, e) ∈ Library.Mini.resources s q) :
  Logic.Indexed.Valid m k e

Theseus.Library.Mini.Ready.prefix {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.Ready m s q phase) {i : Nat} (lt : i < q.cap) :
  (Library.Mini.slots q.items q.cap)[i]? ≠ some Addr.null ↔ i < q.size

Theseus.Library.Mini.Ready.transport {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.Ready m s q phase) (keep : ∀ (j : Nat), q.owns s j ∨ q.plan.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.Ready out s q phase

Theseus.Library.Mini.Ready.extend {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.Ready m s q phase) (keep : ∀ (j : Nat), Library.Mini.Kept m out j) (rt : out.constantFloor = none) :
  Library.Mini.Ready out s q phase

Theseus.Library.Mini.representation.split {s : Library.Mini.Site} {q : Library.Mini.State} {γ : Iris.GName}
  (legal : q.Legal) :
  Library.Mini.representation γ s q ⊣⊢
    Logic.tickets γ (Library.Mini.vectorBatch s q) ∗
      Library.Mini.storage γ q.table q.items q.cap ∗ Logic.tickets γ (Library.Mini.itemsBatch q.plan q.items)

Theseus.Library.Mini.representation.read {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  {γ : Iris.GName} (l : Library.Mini.Layout m s q phase) :
  Logic.Indexed.heap γ m ∗ Library.Mini.representation γ s q ⊢ ⌜Library.Mini.Ready m s q phase⌝

Theseus.Library.Mini.representation.exchange {m out : Memory} {s : Library.Mini.Site} {q next : Library.Mini.State}
  {phase : Phase} {γ : Iris.GName} (h : Library.Mini.Ready m s q phase) (post : Library.Mini.Ready out s next phase)
  (source : ∀ (j : Nat), next.dynamic j → q.dynamic j ∨ m.blocks.size ≤ j)
  (keep : ∀ (j : Nat), j < m.blocks.size → ¬q.owns s j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Library.Mini.representation γ s q ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.representation γ s next)

Theseus.Library.Mini.representation.inspect {s : Library.Mini.Site} {q : Library.Mini.State} {m : Memory}
  {x : Library.Mini.Item} {i : Nat} {γ : Iris.GName} (l : Library.Mini.Layout m s q) (borrow : q.Borrow i x) :
  Logic.Indexed.heap γ m ∗ Library.Mini.representation γ s q ⊢ ⌜Library.Mini.Projection m x⌝

Theseus.Library.Mini.Inside.element {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  {p : Program} {i : Nat} {x : Library.Mini.Item} {idx : Expr} (h : Library.Mini.Inside m s q phase)
  (r : Library.Mini.Ready m s q phase) (borrow : q.Borrow i x) (pos index : String)
  (read : Logic.Eval p idx m (Value.num ↑i) m) :
  Logic.Eval p (Library.Mini.Source.element pos index idx) m (Value.loc x.loc) m

Theseus.Library.Mini.size {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) :
  Library.Method.Observation p m s.loc Library.Mini.sizeName Library.Method.Arg.none (Value.num ↑q.size)

Theseus.Library.Mini.capacity {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) :
  Library.Method.Observation p m s.loc Library.Mini.capacityName Library.Method.Arg.none (Value.num ↑q.cap)

Theseus.Library.Mini.access {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program} {i : Nat}
  {x : Library.Mini.Item} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : q.Borrow i x) :
  Library.Method.Observation p m s.loc Library.Mini.atName (Library.Method.Arg.val "d25" ↑i) (Value.loc x.loc)

Theseus.Library.Mini.observers {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Observers p Library.Mini.concrete

Theseus.Library.Mini.View.receiver {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State} {c : Info}
  {p : Program} {m : Memory} {e : Expr} {cat : Cat} {loc : String} (live : v.live s q m)
  (base : Logic.Eval p e m (Value.loc s.loc) m) :
  Logic.Eval p (Expr.unary { ty := Library.Mini.ty.ptr, cat := cat, atLoc := loc } "&" false (Expr.cast c "NoOp" e)) m
    (Value.ptr s.loc) m

Theseus.Library.Mini.Read.use {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {value : Value} {w : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {e : Expr} {cost : Nat} (h : Library.Mini.Read γ p v s q m e value cost k vs)
  (next :
    ∀ (out : Memory),
      v.live s q out →
        (Logic.Indexed.Changes m out cost fun x => False) →
          Logic.Indexed.heap γ out ∗ v.own γ s q ∗ R ⊢ Logic.wp p (State.live k (value :: vs) out) w Φ) :
  Logic.Indexed.heap γ m ∗ v.own γ s q ∗ R ⊢ Logic.wp p (State.live (Instr.eval e :: k) vs m) w Φ

Theseus.Library.Mini.Observers.readSize {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State}
  {i : Info} {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {self : Expr}
  (spec : Library.Mini.Observers p v) (live : v.live s q m) (receiver : Logic.Eval p self m (Value.ptr s.loc) m)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Library.Mini.Read γ p v s q m (Expr.call i Library.Mini.sizeName [self]) (Value.num ↑q.size) 1 k vs

Theseus.Library.Mini.Observers.readCapacity {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State}
  {i : Info} {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {self : Expr}
  (spec : Library.Mini.Observers p v) (live : v.live s q m) (receiver : Logic.Eval p self m (Value.ptr s.loc) m)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Library.Mini.Read γ p v s q m (Expr.call i Library.Mini.capacityName [self]) (Value.num ↑q.cap) 1 k vs

Theseus.Library.Mini.Observers.readAt {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State}
  {i : Info} {a : Nat} {x : Library.Mini.Item} {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack}
  {self index : Expr} (spec : Library.Mini.Observers p v) (live : v.live s q m)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (ordinary : Logic.Object.Ordinary k) (borrow : q.Borrow a x)
  (idx : Logic.Eval p index m (Value.num ↑a) m) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Library.Mini.Read γ p v s q m (Expr.call i Library.Mini.atName [self, index]) (Value.loc x.loc) 2 k vs

Theseus.Library.Mini.Observers.readAddress {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State}
  {i : Info} {a : Nat} {x : Library.Mini.Item} {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack}
  {self index : Expr} (spec : Library.Mini.Observers p v) (live : v.live s q m)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (ordinary : Logic.Object.Ordinary k) (borrow : q.Borrow a x)
  (idx : Logic.Eval p index m (Value.num ↑a) m) (room : m.blocks.size + 2 ≤ 2 ^ 31) {loc : String} :
  Library.Mini.Read γ p v s q m
    (Expr.unary { ty := Library.Mini.trackedTy.ptr, cat := Cat.prvalue, atLoc := loc } "&" false
      (Expr.call i Library.Mini.atName [self, index]))
    (Value.ptr x.loc) 2 k vs

Theseus.Library.Mini.Observers.readValue {v : Library.Mini.View} {s : Library.Mini.Site} {q : Library.Mini.State}
  {i n f : Info} {a : Nat} {x : Library.Mini.Item} {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack}
  {self index : Expr} (spec : Library.Mini.Observers p v) (live : v.live s q m)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (ordinary : Logic.Object.Ordinary k) (borrow : q.Borrow a x)
  (idx : Logic.Eval p index m (Value.num ↑a) m) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Library.Mini.Read γ p v s q m
    (Expr.cast n "LValueToRValue" (Expr.member f (Expr.call i Library.Mini.atName [self, index]) Library.Mini.valueId))
    (Value.num x.value) 2 k vs
```

## Iterator ranges and cursor operators

```lean
Theseus.Logic.Iter.Span.read {m : Memory} {p q : Logic.Iter.Position} {γ : Iris.GName} {x : Value} {xs : List Value}
  (span : Logic.Iter.Span m p q) (length : p.index + (x :: xs).length = q.index) (ready : x ≠ Value.uninit) :
  Logic.Indexed.heap γ m ∗ Logic.Iter.borrow γ p (x :: xs) ⊢
    ⌜m.load (Value.loc p.addr) = Except.ok x ∧ Logic.Iter.Span m p.next q⌝

Theseus.Logic.Iter.Span.increment {m : Memory} {p q : Logic.Iter.Position} {b : Block} {prog : Program} {info : Info}
  {e : Expr} {a : Addr} {g : Nat} (span : Logic.Iter.Span m p q) (more : p.index < q.index)
  (lhs : Logic.Eval prog e m (Value.loc a) m)
  (h : Logic.Indexed.Slot m a b g p.owner.ty.ptr Phase.live (Value.ptr p.addr)) :
  have out := Logic.Indexed.put m a b (Value.ptr p.next.addr);
  Logic.Eval prog (Expr.unary info "++" false e) m (Value.loc a) out ∧ Logic.Iter.Span out p.next q

Theseus.Logic.Iter.Span.dereference {m : Memory} {p q : Logic.Iter.Position} {prog : Program} {info : Info} {e : Expr}
  (span : Logic.Iter.Span m p q) (more : p.index < q.index) (read : Logic.Eval prog e m (Value.ptr p.addr) m) :
  Logic.Eval prog (Expr.unary info "*" false e) m (Value.loc p.addr) m

Theseus.Logic.Iter.Span.preserve {m out : Memory} {p q : Logic.Iter.Position} {n : Nat} {W : Nat → Prop}
  (h : Logic.Iter.Span m p q) (writes : Logic.Indexed.Changes m out n W) : Logic.Iter.Span out p q

Theseus.Logic.Iter.Span.incompatible {m : Memory} {p q : Logic.Iter.Position} (foreign : p.owner ≠ q.owner) :
  ¬Logic.Iter.Span m p q

Theseus.Logic.Iter.Span.cannot_advance_end {m : Memory} {p : Logic.Iter.Position} : ¬Logic.Iter.Span m p.next p

Theseus.Logic.Iter.borrow.lookup {m : Memory} {p : Logic.Iter.Position} {i : Nat} {γ : Iris.GName} {x : Value}
  {xs : List Value} (atIndex : xs[i]? = some x) :
  Logic.Indexed.heap γ m ∗ Logic.Iter.borrow γ p xs ⊢
    ⌜∃ b, Logic.Indexed.Slot m (p.owner.addr (p.index + i)) b p.owner.generation p.owner.ty Phase.live x⌝

Theseus.Logic.Iter.borrow.retired {m : Memory} {p : Logic.Iter.Position} {γ : Iris.GName} {x : Value} {xs : List Value}
  (gone : m.blocks[p.owner.block]? = some none) : Logic.Indexed.heap γ m ∗ Logic.Iter.borrow γ p (x :: xs) ⊢ False

Theseus.Logic.Iter.borrow.replaced {m : Memory} {p : Logic.Iter.Position} {b : Block} {γ : Iris.GName} {x : Value}
  {xs : List Value} (now : m.blocks[p.owner.block]? = some (some b)) (changed : b.generation ≠ p.owner.generation) :
  Logic.Indexed.heap γ m ∗ Logic.Iter.borrow γ p (x :: xs) ⊢ False

Theseus.Logic.Iter.borrow.exclusive {p : Logic.Iter.Position} {γ : Iris.GName} {x : Value} {xs : List Value} {y : Value}
  {ys : List Value} : Logic.Iter.borrow γ p (x :: xs) ∗ Logic.Iter.borrow γ p (y :: ys) ⊢ False

Theseus.Logic.Iter.borrow.split (γ : Iris.GName) (p : Logic.Iter.Position) (xs ys : List Value) :
  Logic.Iter.borrow γ p (xs ++ ys) ⊢
    Logic.Iter.borrow γ p xs ∗ Logic.Iter.borrow γ { owner := p.owner, index := p.index + xs.length } ys

Theseus.Logic.Iter.borrow.join (γ : Iris.GName) (p : Logic.Iter.Position) (xs ys : List Value) :
  Logic.Iter.borrow γ p xs ∗ Logic.Iter.borrow γ { owner := p.owner, index := p.index + xs.length } ys ⊢
    Logic.Iter.borrow γ p (xs ++ ys)

Theseus.Logic.Iter.Live.retired {m : Memory} {o : Logic.Iter.Owner} (gone : m.blocks[o.block]? = some none) :
  ¬Logic.Iter.Live m o

Theseus.Logic.Iter.Live.ended {m : Memory} {o : Logic.Iter.Owner} {b : Block} (now : m.blocks[o.block]? = some (some b))
  (dead : b.phase ≠ Phase.live) : ¬Logic.Iter.Live m o

Theseus.Logic.Iter.Live.eq {m : Memory} {o : Logic.Iter.Owner} {i j : Nat} {prog : Program} {info : Info} {l r : Expr}
  (h : Logic.Iter.Live m o) (hi : i ≤ o.size) (hj : j ≤ o.size) (ty : info.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing prog (State.live (Instr.eval (Expr.binary info "==" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary info "==" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary info "==" true :: k) vs m])
  (left : Logic.Eval prog l m (Value.ptr (o.addr i)) m) (right : Logic.Eval prog r m (Value.ptr (o.addr j)) m) :
  Logic.Eval prog (Expr.binary info "==" l r) m (boolean (i == j)) m

Theseus.Logic.Iter.Live.ne {m : Memory} {o : Logic.Iter.Owner} {i j : Nat} {prog : Program} {info : Info} {l r : Expr}
  (h : Logic.Iter.Live m o) (hi : i ≤ o.size) (hj : j ≤ o.size) (ty : info.ty = Ty.bool)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing prog (State.live (Instr.eval (Expr.binary info "!=" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary info "!=" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary info "!=" true :: k) vs m])
  (left : Logic.Eval prog l m (Value.ptr (o.addr i)) m) (right : Logic.Eval prog r m (Value.ptr (o.addr j)) m) :
  Logic.Eval prog (Expr.binary info "!=" l r) m (boolean (i != j)) m

Theseus.Logic.Iter.Live.end_not_readable {m : Memory} {o : Logic.Iter.Owner} (h : Logic.Iter.Live m o) :
  m.load (Value.loc (o.addr o.size)) = Except.error (Fault.ub "out-of-bounds access")

Theseus.Logic.Iter.Live.distance {m : Memory} {o : Logic.Iter.Owner} {i : Nat} (h : Logic.Iter.Live m o)
  (_le : i ≤ o.size) : m.diff (Value.ptr (o.addr i)) (Value.ptr (o.addr 0)) = Except.ok ↑i

Theseus.Logic.Iter.Live.designate {m : Memory} {o : Logic.Iter.Owner} {i : Nat} (h : Logic.Iter.Live m o)
  (lt : i < o.size) : m.designate (Value.ptr (o.addr i)) = Except.ok (Value.loc (o.addr i))

Theseus.Logic.Iter.Live.offset {m : Memory} {o : Logic.Iter.Owner} {i j : Nat} (h : Logic.Iter.Live m o)
  (le : i + j ≤ o.size) : m.offset (Value.ptr (o.addr i)) ↑j = Except.ok (Value.ptr (o.addr (i + j)))

Theseus.Logic.Iter.Live.preserve {m out : Memory} {o : Logic.Iter.Owner} {n : Nat} {W : Nat → Prop}
  (h : Logic.Iter.Live m o) (writes : Logic.Indexed.Changes m out n W) : Logic.Iter.Live out o

Theseus.Logic.Iter.Live.replaced {m : Memory} {o : Logic.Iter.Owner} {b : Block}
  (now : m.blocks[o.block]? = some (some b)) (different : b.generation ≠ o.generation) : ¬Logic.Iter.Live m o

Theseus.Library.Search.reallocate {m : Memory} {p q : Logic.Iter.Position} {b : Block} {xs : List Int} {n : Nat}
  {prog : Program} {e : Expr} {i ai di : Info} {es : List Expr} {k : Code} {vs : Stack} (span : Logic.Iter.Span m p q)
  (old : Logic.Indexed.Allocation m p.owner.block b (Storage.dynamic true) Ty.int p.owner.size)
  (plain : Library.Dynamic.Plain b) (type : i.ty = Ty.int.ptr) (bound : Logic.Eval prog e m (Value.num ↑n) m)
  (elem : ai.ty = Ty.int.array n) (clauses : Library.Dynamic.Clauses prog es xs) (space : xs.length ≤ n)
  (positive : 0 < n) (scope : Library.Dynamic.Scoped m) (room : m.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) :
  have fresh := Library.Dynamic.install m (Library.Dynamic.array n xs);
  have out := Library.Dynamic.released fresh p.owner.block;
  have newOwner := Library.Search.replacement m n;
  Logic.Eval prog (Expr.newObj i (some e) (some (Expr.initList ai es))) m (Value.ptr (Library.Dynamic.addr m)) fresh ∧
    Logic.Iter.Span fresh p q ∧
      ¬Logic.Iter.Span fresh p { owner := newOwner, index := n } ∧
        Logic.To prog (State.live (Instr.free di true :: k) (Value.ptr (p.owner.addr 0) :: vs) fresh)
            (State.live k (Value.unit :: vs) out) ∧
          (∀ (j : Nat), ¬Logic.Iter.Valid out { owner := p.owner, index := j }) ∧
            Logic.Iter.Span out { owner := newOwner, index := 0 } { owner := newOwner, index := n }

Theseus.Library.Search.dynamic_positions {m : Memory} {xs : List Int} {n : Nat} (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) (positive : 0 < n) :
  Logic.Iter.Live (Library.Dynamic.install m (Library.Dynamic.array n xs)) (Library.Search.replacement m n)

Theseus.Library.Search.First.unique {α : Type} {key : α} {xs : List α} {i j : Nat} (hi : Library.Search.First key xs i)
  (hj : Library.Search.First key xs j) : i = j

Theseus.Library.Search.First.miss {α : Type} {key : α} {xs : List α} {i : Nat} (h : Library.Search.First key xs i) :
  i = xs.length ↔ ¬key ∈ xs

Theseus.Library.Search.seek_first {α : Type} [DecidableEq α] (key : α) (xs : List α) :
  Library.Search.First key xs (Library.Search.seek key xs)

Theseus.Library.Search.seek_repeat {α : Type} [DecidableEq α] (key : α) (xs : List α) :
  Library.Search.seek key (key :: key :: xs) = 0

Theseus.Library.Search.seek_empty {α : Type} [DecidableEq α] (key : α) : Library.Search.seek key [] = 0

Theseus.Library.Search.seek_miss {α : Type} [DecidableEq α] (key : α) (xs : List α) :
  Library.Search.seek key xs = xs.length ↔ ¬key ∈ xs

Theseus.Library.Search.first_subrange {α : Type} [DecidableEq α] (left xs right : List α) (key : α) :
  have i := left.length + Library.Search.seek key xs;
  i ≤ left.length + xs.length ∧
    (i < left.length + xs.length → (left ++ xs ++ right)[i]? = some key) ∧
      ∀ (j : Nat), left.length ≤ j → j < i → (left ++ xs ++ right)[j]? ≠ some key

Theseus.Library.Search.reject_later_duplicate {α : Type} {i : Nat} (key : α) (xs : List α) (positive : 0 < i) :
  ¬Library.Search.First key (key :: key :: xs) i

Theseus.Library.Search.reject_false_hit {α : Type} {i : Nat} (key : α) (xs : List α) (absent : ¬key ∈ xs)
  (inside : i < xs.length) : ¬Library.Search.First key xs i

Theseus.Library.Search.selected (c : Library.Search.Selection) :
  Library.Search.Matches Library.Search.library c.template c.symbols

Theseus.Library.Search.Matches.link {h p : Program} {d : Library.Search.Template} {s : Library.Search.Symbols}
  (checked : Library.Search.Matches h d s) (linked : Header.Linked h p) : Library.Search.Matches p d s

Theseus.Library.Search.linked {p : Program} (link : Header.Linked Library.Search.library p)
  (c : Library.Search.Selection) : Library.Search.Matches p c.template c.symbols

Theseus.Library.Search.Selection.distinct (a b : Library.Search.Selection) (m n : Library.Search.Mode)
  (diff : a ≠ b ∨ m ≠ n) : a.template.fn m ≠ b.template.fn n

Theseus.Library.Search.Selection.fresh (c : Library.Search.Selection) : c.symbols.Fresh

Theseus.Library.Search.reject_mixed_names :
  ¬Library.Search.Matches Library.Search.library Library.Search.Selection.int2.template
      Library.Search.Selection.uint2.symbols

Theseus.Library.Search.dereference {p : Program} {m : Memory} {d : Library.Search.Template} {δ : Library.Search.Symbols}
  {s : Library.Search.CursorSite} {b c : Block} {pos stop : Logic.Iter.Position}
  (checked : Library.Search.Matches p d δ) (h : Library.Search.CursorAt m d s pos b c)
  (span : Logic.Iter.Span m pos stop) (more : pos.index < stop.index) :
  Library.Method.Observation p m s.loc d.opRead Library.Method.Arg.none (Value.loc pos.addr)

Theseus.Library.Search.increment {p : Program} {m : Memory} {d : Library.Search.Template} {δ : Library.Search.Symbols}
  {s : Library.Search.CursorSite} {b c : Block} {pos stop : Logic.Iter.Position} {i : Info} {order : List Nat}
  {stack vs : Stack} {k : Code} (checked : Library.Search.Matches p d δ) (h : Library.Search.CursorAt m d s pos b c)
  (span : Logic.Iter.Span m pos stop) (more : pos.index < stop.index)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i d.opInc order :: k) stack m)
    (State.live k (Value.loc s.loc :: vs)
      (Library.Method.padded (Logic.Indexed.put m s.field c (Value.ptr pos.next.addr)) 1))

Theseus.Library.Search.equal {p : Program} {m : Memory} {d : Library.Search.Template} {δ : Library.Search.Symbols}
  {s u : Library.Search.CursorSite} {b c z y : Block} {pos stop : Logic.Iter.Position}
  (checked : Library.Search.Matches p d δ) (h : Library.Search.CursorAt m d s pos b c)
  (other : Library.Search.CursorAt m d u stop z y) (owner : pos.owner = stop.owner) (left : Logic.Iter.Valid m pos)
  (right : Logic.Iter.Valid m stop) :
  Library.Method.Observation p m s.loc d.opEq (Library.Method.Arg.record δ.equal d.cls u.loc)
    (boolean (pos.index == stop.index))

Theseus.Library.Search.unequal {p : Program} {m : Memory} {d : Library.Search.Template} {δ : Library.Search.Symbols}
  {s u : Library.Search.CursorSite} {b c z y : Block} {pos stop : Logic.Iter.Position} {i : Info} {order : List Nat}
  {stack vs : Stack} {k : Code} (checked : Library.Search.Matches p d δ) (h : Library.Search.CursorAt m d s pos b c)
  (other : Library.Search.CursorAt m d u stop z y) (owner : pos.owner = stop.owner) (left : Logic.Iter.Valid m pos)
  (right : Logic.Iter.Valid m stop) (hd : gather order stack = ([Value.ptr s.loc, Value.loc u.loc], vs))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i d.opNe order :: k) stack m)
    (State.live k (boolean (pos.index != stop.index) :: vs) (Library.Method.padded m 2))

Theseus.Library.Search.CursorAt.advance {m : Memory} {d : Library.Search.Template} {s : Library.Search.CursorSite}
  {pos : Logic.Iter.Position} {b c : Block} (h : Library.Search.CursorAt m d s pos b c) :
  Library.Search.CursorAt (Logic.Indexed.put m s.field c (Value.ptr pos.next.addr)) d s pos.next b
    { storage := c.storage, phase := c.phase, localDecl := c.localDecl, owedAt := c.owedAt, generation := c.generation,
      ty := c.ty, size := c.size, fill := c.fill, cells := c.cells.insert s.field.index (Value.ptr pos.next.addr),
      scalarPrefix := c.scalarPrefix, variants := c.variants, fields := c.fields, position := c.position,
      destructor := c.destructor, recordBytes := c.recordBytes, elements := c.elements, pending := c.pending,
      arraySite := c.arraySite, rowSite := c.rowSite, whole := c.whole, derivedRoot := c.derivedRoot,
      zeroed := c.zeroed }

Theseus.Library.Search.CursorAt.keep {m : Memory} {d : Library.Search.Template} {s u : Library.Search.CursorSite}
  {pos stop : Logic.Iter.Position} {b c z y : Block} (h : Library.Search.CursorAt m d s pos b c)
  (other : Library.Search.CursorAt m d u stop z y) (away : s.field.block ≠ u.field.block) (v : Value) :
  Library.Search.CursorAt (Logic.Indexed.put m s.field c v) d u stop z y
```

## Record deletion and observed destruction

```lean
Theseus.Library.Method.Direct.destroying {m : Memory} {a : Addr} {b : Block} {cls : String}
  (h : Library.Method.Direct m a b cls) :
  Library.Method.Direct (Library.Method.Direct.during m a b) a
    { storage := b.storage, phase := Phase.destroying, localDecl := b.localDecl, owedAt := b.owedAt,
      generation := b.generation, ty := b.ty, size := b.size, fill := b.fill, cells := b.cells,
      scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
      destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
      arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
      zeroed := b.zeroed }
    cls

Theseus.Library.Method.Direct.destroy {p : Program} {m : Memory} {a : Addr} {b : Block} {cls name : String} {k : Code}
  {vs : Stack} {code : Stmt} (h : Library.Method.Direct m a b cls) (zero : a.index = 0) (live : b.phase = Phase.live)
  (ok : b.owedAt = none) (named : name.isEmpty = false)
  (defn :
    List.find? (fun x => x.name == name) p.funcs =
      some
        { name := name, params := [{ id := "this", ty := (Ty.record cls).ptr }], result := Ty.void, body := code,
          nonThrowing := true })
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy name (Value.loc a) :: k) vs m)
    (State.live (Instr.exec code :: Instr.endCall name Ty.void :: Instr.barrier :: Library.Method.Direct.cleanup a k) vs
      (Library.Method.frame cls a Library.Method.Arg.none (Library.Method.Direct.during m a b)))
    [RollbackTrace.Event.entered { addr := a, generation := b.generation, dtor := name }]

Theseus.Library.Method.Direct.delete {p : Program} {m : Memory} {b : Block} {cls name : String} {j : Nat} {k : Code}
  {vs : Stack} {i : Info} (h : Library.Method.Direct m { block := j } b cls) (live : b.phase = Phase.live)
  (dynamic : b.storage = Storage.dynamic false) (dtor : b.destructor = some name) :
  Logic.To p (State.live (Instr.free i false :: k) (Value.ptr { block := j } :: vs) m)
    (State.live (Instr.destroy name (Value.loc { block := j }) :: k) (Value.unit :: vs) m)

Theseus.Library.TwoFields.size {m : Memory} {root : Nat} : (Library.TwoFields.erase m root).blocks.size = m.blocks.size

Theseus.Library.TwoFields.dead {m : Memory} {j root : Nat} (bound : root + 2 < m.blocks.size)
  (inside : Library.TwoFields.owns root j) : (Library.TwoFields.erase m root).blocks[j]? = some none

Theseus.Library.TwoFields.other {m : Memory} {j root : Nat} (outside : ¬Library.TwoFields.owns root j) :
  (Library.TwoFields.erase m root).blocks[j]? = m.blocks[j]?

Theseus.Library.TwoFields.erased {m : Memory} {j root : Nat} (inside : Library.TwoFields.owns root j) (c : Block) :
  Library.TwoFields.erase (Library.OneField.replace m j c) root = Library.TwoFields.erase m root

Theseus.Library.TwoFields.release {m : Memory} {root : Nat} {b : Block} {a d : String} {i l : Nat} {t u : Ty}
  {v w : Value} (shape : Library.TwoFields.Shape b root a d i l) (header : m.blocks[root]? = some (some b))
  (first : m.blocks[root + 1]? = some (some (Library.OneField.ended (Library.OneField.member root i t v))))
  (last : m.blocks[root + 2]? = some (some (Library.OneField.ended (Library.OneField.member root l u w)))) :
  m.finishDestruction (Value.loc { block := root }) = Library.TwoFields.erase m root

Theseus.Library.TwoFields.teardown {m : Memory} {root : Nat} {b : Block} {a d : String} {i l : Nat} {t u : Ty}
  {v w : Value} {p : Program} {k : Code} {vs : Stack} (shape : Library.TwoFields.Shape b root a d i l)
  (header : m.blocks[root]? = some (some b))
  (first : m.blocks[root + 1]? = some (some (Library.OneField.member root i t v)))
  (last : m.blocks[root + 2]? = some (some (Library.OneField.member root l u w))) (st : Memory.scalarElement t = true)
  (su : Memory.scalarElement u = true) :
  Logic.To p (State.live (Instr.destroyMembers (Value.loc { block := root }) :: k) vs m)
    (State.live k vs (Library.TwoFields.erase m root))

Theseus.Library.Mini.Source.trackedCtor_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.trackedCtorName) p.funcs = some Library.Mini.Source.trackedCtor

Theseus.Library.Mini.Source.trackedCopy_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.trackedCopyName) p.funcs = some Library.Mini.Source.trackedCopy

Theseus.Library.Mini.Source.trackedMove_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.trackedMoveName) p.funcs = some Library.Mini.Source.trackedMove

Theseus.Library.Mini.Source.trackedAssign_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.trackedAssignName) p.funcs = some Library.Mini.Source.trackedAssign

Theseus.Library.Mini.Source.trackedDtor_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.trackedDtorName) p.funcs = some Library.Mini.Source.trackedDtor

Theseus.Library.Mini.Tracked.Members.dynamic {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {phase : Phase} (h : Library.Mini.ItemAt m q x phase) : Library.Mini.Tracked.Members m q x

Theseus.Library.Mini.Tracked.Members.transport {m out : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  (h : Library.Mini.Tracked.Members m q x) (keep : ∀ (j : Nat), x.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.Tracked.Members out q x

Theseus.Library.Mini.Tracked.Members.in_body {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {arg : Library.Method.Arg} (h : Library.Mini.Tracked.Members m q x) :
  Library.Mini.Tracked.Members (Library.Method.body Library.Mini.trackedCls x.loc arg m) q x

Theseus.Library.Mini.Tracked.Members.self {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {s : String} (h : Library.Mini.Tracked.Members m q x) (r : Library.Mini.Tracked.Receiver m x) :
  Logic.Eval p (Library.Mini.Source.self s Library.Mini.trackedTy) m (Value.loc x.loc) m

Theseus.Library.Mini.Tracked.Members.plan_ptr {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {s : String} (h : Library.Mini.Tracked.Members m q x) (r : Library.Mini.Tracked.Receiver m x) :
  Logic.Eval p (Library.Mini.Source.load s Library.Mini.Source.itemPlan Library.Mini.trackedTy) m (Value.ptr q.loc) m

Theseus.Library.Mini.Tracked.counter {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {b : Library.Mini.Budget} {s : String} (h : Library.Mini.Tracked.Members m q x)
  (r : Library.Mini.Tracked.Receiver m x) (a : Library.Mini.PlanAt m q b) :
  Logic.Eval p (Library.Mini.Source.counter s) m (Value.loc q.destroyed) m

Theseus.Library.Mini.Tracked.test {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {b : Library.Mini.Budget} (h : Library.Mini.Tracked.Members m q x) (r : Library.Mini.Tracked.Receiver m x)
  (a : Library.Mini.PlanAt m q b) :
  Logic.Eval p Library.Mini.Source.belowMax m (boolean (decide (b.destroyed < 2147483647))) m

Theseus.Library.Mini.Tracked.record {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt m q b) :
  Library.Mini.PlanAt (Library.Mini.Tracked.counted m q b) q b.record ∧
    Logic.Indexed.Changes m (Library.Mini.Tracked.counted m q b) 0 q.owns

Theseus.Library.Mini.Tracked.bump {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {b : Library.Mini.Budget} (h : Library.Mini.Tracked.Members m q x) (r : Library.Mini.Tracked.Receiver m x)
  (a : Library.Mini.PlanAt m q b) (legal : b.Legal) (ok : b.destroyed < 2147483647) :
  Logic.Exec p Library.Mini.Source.bump m (Library.Mini.Tracked.increase m q b)

Theseus.Library.Mini.Tracked.body {p : Program} {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  {b : Library.Mini.Budget} (h : Library.Mini.Tracked.Members m q x) (a : Library.Mini.PlanAt m q b) (legal : b.Legal) :
  Logic.Exec p Library.Mini.Source.trackedDtor.body
    (Library.Method.frame Library.Mini.trackedCls x.loc Library.Method.Arg.none m)
    (Library.Method.frame Library.Mini.trackedCls x.loc Library.Method.Arg.none (Library.Mini.Tracked.counted m q b))

Theseus.Library.Mini.Tracked.active {m : Memory} {q : Library.Mini.Plan} {x : Library.Mini.Item}
  (h : Library.Mini.ItemAt m q x) : Library.Mini.ItemAt (Library.Mini.Tracked.during m x) q x Phase.destroying

Theseus.Library.Mini.Tracked.during_plan {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j)
  (hdr : Block := x.header) : Library.Mini.PlanAt (Library.Mini.Tracked.during m x hdr) q b

Theseus.Library.Mini.Tracked.counted_plan {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j)
  (hdr : Block := x.header) :
  Library.Mini.PlanAt (Library.Mini.Tracked.done m q b x hdr) q b.record ∧
    Logic.Indexed.Changes (Library.Mini.Tracked.during m x hdr) (Library.Mini.Tracked.done m q b x hdr) 1 q.owns

Theseus.Library.Mini.Tracked.destroy {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.ItemAt m q x) (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j)
  (legal : b.Legal) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy Library.Mini.trackedDtorName (Value.loc x.loc) :: k) vs m)
    (State.live k vs (Library.TwoFields.erase (Library.Mini.Tracked.done m q b x) x.root))
    [RollbackTrace.Event.entered { addr := x.loc, generation := 0, dtor := Library.Mini.trackedDtorName }]

Theseus.Library.Mini.Tracked.delete {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} {k : Code} {vs : Stack} {i : Info} {e : Expr} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.ItemAt m q x) (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j)
  (legal : b.Legal) (room : m.blocks.size + 1 ≤ 2 ^ 31) (arg : Logic.Eval p e m (Value.ptr x.loc) m) :
  ∃ out,
    Logic.Segment p (State.live (Instr.eval (Expr.deleteObj i false e) :: k) vs m) (State.live k (Value.unit :: vs) out)
        [RollbackTrace.Event.entered { addr := x.loc, generation := 0, dtor := Library.Mini.trackedDtorName }] ∧
      Library.Mini.PlanAt out q b.record ∧
        out.scopes = m.scopes ∧
          out.blocks.size = m.blocks.size + 1 ∧
            out.blocks[m.blocks.size]? = some none ∧
              (∀ (j : Nat), x.owns j → out.blocks[j]? = some none) ∧
                ∀ (j : Nat), j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Tracked.Disposed.expired {m out : Memory} {q : Library.Mini.Plan} {x : Library.Mini.Item}
  (h : Library.Mini.Tracked.Disposed m out q x) : ¬∃ b, out.blocks[x.root]? = some (some b)

Theseus.Library.Mini.Tracked.exchange {γ : Iris.GName} {m out : Memory} {q : Library.Mini.Plan} {x : Library.Mini.Item}
  {b : Library.Mini.Budget} (elem : Library.Mini.ItemAt m q x) (plan : Library.Mini.PlanAt m q b)
  (after : Library.Mini.PlanAt out q b.record) (facts : Library.Mini.Tracked.Disposed m out q x) :
  Logic.Indexed.heap γ m ∗ Library.Mini.item γ q x ∗ Library.Mini.budget γ q b ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.budget γ q b.record)

Theseus.Library.Mini.Tracked.delete_rule {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Tracked.Delete p Library.Mini.Tracked.concrete Library.Mini.concretePlan
```

## Empty construction and in-capacity reserve

```lean
Theseus.Library.Mini.Fresh.reserve (f : Library.Mini.Fresh) (budget : f.bs.size + 6 ≤ 2 ^ 31) :
  f.before.reserveLocal f.binding = Except.ok (f.destination, f.site.loc)

Theseus.Library.Mini.Fresh.beginRecord {f : Library.Mini.Fresh} {p : Program} (nz : f.bs.size ≠ 0)
  (budget : f.bs.size + 6 ≤ 2 ^ 31) :
  f.destination.beginRecord Library.Mini.Source.record.fields (some Library.Mini.ty) p.records none none false
      (some f.site.loc) =
    Except.ok (f.started, Value.loc f.site.loc)

Theseus.Library.Mini.Fresh.root (f : Library.Mini.Fresh) (q : Library.Mini.State) (k : Nat) (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) :
  Library.Method.Direct (f.stage q k) f.site.loc (f.site.header Phase.constructing) Library.Mini.cls

Theseus.Library.Mini.Fresh.prior_plan (f : Library.Mini.Fresh) (q : Library.Mini.State) {r : Library.Mini.Plan}
  (h : Library.Mini.PlanLayout f.before r) (k : Nat) : Library.Mini.PlanLayout (f.stage q k) r

Theseus.Library.Mini.Fresh.write {f : Library.Mini.Fresh} {q : Library.Mini.State} {id name : String} {a : Addr}
  (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (u : Library.Mini.Column) :
  (f.frame id name a q (u.number - 1)).initField (Value.loc f.site.loc) u.field (Library.Mini.Column.value q u) =
    Except.ok (f.frame id name a q u.number)

Theseus.Library.Mini.Fresh.empty_body {f : Library.Mini.Fresh} {p : Program} {r : Library.Mini.Plan}
  (h : Library.Mini.PlanLayout f.before r) :
  Logic.Exec p Library.Mini.Source.ctor.body (f.emptyFrame r 0) (f.emptyFrame r 4)

Theseus.Library.Mini.Fresh.publish (f : Library.Mini.Fresh) (q : Library.Mini.State) :
  (Library.Method.padded (f.stage q 4) 1).onExit Library.Mini.dtorName (Value.loc f.site.loc) = f.after q

Theseus.Library.Mini.Fresh.after_vector (f : Library.Mini.Fresh) (q : Library.Mini.State) (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) : Library.Mini.VectorAt (f.after q) f.site q

Theseus.Library.Mini.Fresh.ready {r : Library.Mini.Plan} {f : Library.Mini.Fresh}
  (h : Library.Mini.PlanLayout f.before r) :
  Library.Mini.Ready (f.after (Library.Mini.State.empty r)) f.site (Library.Mini.State.empty r)

Theseus.Library.Mini.Fresh.launch {p : Program} {f : Library.Mini.Fresh} {i : Info} {k : Code} {vs : Stack}
  {fn id name : String} {a : Addr} {code : Stmt} (link : Header.Linked Library.Mini.library p) (nz : f.bs.size ≠ 0)
  (runtime : f.before.constantFloor = none) (type : i.ty = Library.Mini.ty)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := [Library.Mini.Source.receiver, { id := id, ty := Ty.record name, isRef := true }],
          result := Ty.void, body := code, nonThrowing := true })
  (kind : fn = Library.Mini.ctorName ∨ fn = Library.Mini.moveName) (valid : ∃ b, f.started.element a = Except.ok b)
  (budget : f.bs.size + 6 ≤ 2 ^ 31) (q : Library.Mini.State) :
  launchCtor p i fn [0] (Instr.initLocal i f.binding f.site.loc :: k) (Value.loc a :: vs) f.destination false =
    State.live (Instr.exec code :: f.tail i fn k) vs (f.frame id name a q 0)

Theseus.Library.Mini.Fresh.complete {p : Program} {f : Library.Mini.Fresh} {q : Library.Mini.State} {i : Info}
  {k : Code} {vs : Stack} {fn id name : String} {a : Addr} (nz : f.bs.size ≠ 0) (notMain : fn ≠ "main") :
  Logic.To p (State.live (f.tail i fn k) vs (f.frame id name a q 4)) (State.live k vs (f.after q))

Theseus.Library.Mini.Fresh.construct {p : Program} {f : Library.Mini.Fresh} {r : Library.Mini.Plan} {i : Info}
  {arg : Expr} (link : Header.Linked Library.Mini.library p) (type : i.ty = Library.Mini.ty)
  (h : Library.Mini.PlanLayout f.before r) (ref : Logic.Eval p arg f.destination (Value.loc r.loc) f.destination)
  (space : f.bs.size + 6 ≤ 2 ^ 31) : Logic.Exec p (f.stmt i arg) f.before (f.after (Library.Mini.State.empty r))

Theseus.Library.Mini.Created.issue {m : Memory} {r : Library.Mini.Plan} {f : Library.Mini.Fresh} {γ : Iris.GName}
  (created : Library.Mini.Created f m) (post : Library.Mini.Ready m f.site (Library.Mini.State.empty r)) :
  Logic.Indexed.heap γ f.before ⊢
    |==> (Logic.Indexed.heap γ m ∗ Library.Mini.representation γ f.site (Library.Mini.State.empty r))

Theseus.Library.Mini.Created.lookup {f : Library.Mini.Fresh} {out : Memory} (h : Library.Mini.Created f out) :
  out.lookup f.id = Except.ok (Value.loc f.site.loc)

Theseus.Library.Mini.Constructor.use {p : Program} {v : Library.Mini.View} {pv : Library.Mini.PlanView} {γ : Iris.GName}
  {f : Library.Mini.Fresh} {r : Library.Mini.Plan} {i : Info} {arg : Expr} {k : Code} {vs : Stack} {R : Logic.Assertion}
  {w : Logic.Word} {Φ : Logic.Post} (spec : Library.Mini.Constructor p v pv) (type : i.ty = Library.Mini.ty)
  (plan : pv.live r f.before) (reference : Logic.Eval p arg f.destination (Value.loc r.loc) f.destination)
  (room : f.bs.size + 6 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Mini.Created f out →
        pv.live r out →
          v.live f.site (Library.Mini.State.empty r) out →
            Logic.Indexed.heap γ out ∗ v.own γ f.site (Library.Mini.State.empty r) ∗ R ⊢
              Logic.wp p (State.live k vs out) w Φ) :
  Logic.Indexed.heap γ f.before ∗ R ⊢ Logic.wp p (State.live (Instr.exec (f.stmt i arg) :: k) vs f.before) w Φ

Theseus.Library.Mini.constructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Constructor p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.reserve_same {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Int}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (le : n ≤ ↑q.cap) :
  Library.Method.Observation p m s.loc Library.Mini.reserveName (Library.Method.Arg.val "d28" n) Value.unit

Theseus.Library.Mini.reserve_move_same {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {n : Int} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (le : n ≤ ↑q.cap) :
  Library.Method.Observation p m s.loc Library.Mini.reserveMoveName (Library.Method.Arg.val "d29" n) Value.unit

Theseus.Library.Mini.noGrowth {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.NoGrowth p Library.Mini.concrete

Theseus.Library.Mini.NoGrowth.apply {v : Library.Mini.View} {p : Program} {γ : Iris.GName} {s : Library.Mini.Site}
  {q : Library.Mini.State} {m : Memory} {self arg : Expr} {n : Int} {k : Code} {vs : Stack} {i : Info}
  (spec : Library.Mini.NoGrowth p v) (move : Bool) (live : v.live s q m)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (count : Logic.Eval p arg m (Value.num n) m)
  (fits : Logic.Fits n) (le : n ≤ ↑q.cap) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Library.Mini.Read γ p v s q m
    (Expr.call i (if move = true then Library.Mini.reserveMoveName else Library.Mini.reserveName) [self, arg])
    Value.unit 2 k vs
```

## Upstream operations through a public view

```lean
Theseus.Library.Ring.query_segment {p : Program} {s : Library.Ring.Site} {m : Memory} {q : Library.Circular.Buffer Int}
  {b : Block} (link : Header.Linked Library.Ring.library p) (op : Library.Ring.Query)
  (r : Library.Ring.Readable s m q b) :
  Library.Ring.Observation p m s.loc op.name (Library.Ring.Query.answer q.capacity q.count op)

Theseus.Library.Ring.query_spec {p : Program} (link : Header.Linked Library.Ring.library p) (op : Library.Ring.Query) :
  Library.Ring.Observe p Library.Ring.concrete op

Theseus.Library.Ring.operations {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Operations p Library.Ring.concrete

Theseus.Library.Ring.Client.read {p : Program} {V : Library.Ring.View} {m : Memory} {s : Library.Ring.Site} {n : Nat}
  {γ : Iris.GName} {k : Code} {vs : Stack} {id : String} (api : Library.Ring.Operations p V) (live : V.live s n m)
  (name : m.lookup id = Except.ok (Value.loc s.loc)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (xs : List Int) (op : Library.Ring.Query) (loc : String) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Library.Ring.Client.query loc id op) :: k) vs m) m (V.own s n γ xs) k
    vs (V.afterQuery s n γ xs op m)

Theseus.Library.Ring.Client.append {p : Program} {V : Library.Ring.View} {m : Memory} {s : Library.Ring.Site}
  {n g : Nat} {d : Addr} {x : Int} {γ : Iris.GName} {k : Code} {vs : Stack} {id source : String}
  (api : Library.Ring.Operations p V) (live : V.live s n m) (name : m.lookup id = Except.ok (Value.loc s.loc))
  (arg : m.lookup source = Except.ok (Value.loc d)) (outside : s.outside d) (phase : Logic.Object.Ordinary k)
  (xs : List Int) (room : m.blocks.size + Library.Ring.pushCost n xs ≤ 2 ^ 31) (loc atArg : String) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Library.Ring.Client.push loc atArg id source) :: k) vs m) m
    iprop(V.own s n γ xs ∗ Logic.Indexed.integer γ d g x) k vs (V.afterPush s n γ xs d g x m)

Theseus.Library.Ring.Client.remove {p : Program} {V : Library.Ring.View} {m : Memory} {s : Library.Ring.Site} {n : Nat}
  {x : Int} {γ : Iris.GName} {k : Code} {vs : Stack} {id : String} (api : Library.Ring.Operations p V)
  (live : V.live s n m) (name : m.lookup id = Except.ok (Value.loc s.loc)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 12 ≤ 2 ^ 31) (xs : List Int) (loc : String) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Library.Ring.Client.pop loc id) :: k) vs m) m (V.own s n γ (x :: xs))
    k vs (V.afterPop s n γ x xs m)

Theseus.Library.Ring.Client.exchange {p : Program} {V : Library.Ring.View} {n : Nat} {x : Int} {xs ys : List Int}
  {y : Int} {cost : Nat} (api : Library.Ring.Operations p V) (window : Library.Ring.Model.window n xs x = y :: ys)
  (budget : Library.Ring.pushCost n xs + 12 = cost) : Library.Ring.Client.Exchange p V n xs x y ys cost

Theseus.Library.Ring.Client.roundtrip {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (x : Int) (n : Nat) (pos : 0 < n) : Library.Ring.Client.Exchange p V n [] x x [] 23

Theseus.Library.Ring.Client.overwrite_one {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (old x : Int) : Library.Ring.Client.Exchange p V 1 [old] x x [] 30

Theseus.Library.Ring.Client.overwrite {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (first second x : Int) (xs : List Int) :
  Library.Ring.Client.Exchange p V (xs.length + 2) (first :: second :: xs) x second (xs ++ [x]) 30
```

## Shared traversal and raw-pointer search

```lean
Theseus.Library.Search.CursorSite.inspect {m : Memory} {d : Library.Search.Template} {s : Library.Search.CursorSite}
  {pos : Logic.Iter.Position} {γ : Iris.GName} (site : s.attached d m) :
  Logic.Indexed.heap γ m ∗ s.token d γ pos ⊢ ⌜s.holds d m pos⌝

Theseus.Library.Search.CursorSite.read {p : Program} {m : Memory} {d : Library.Search.Template}
  {δ : Library.Search.Symbols} {s : Library.Search.CursorSite} {pos stop : Logic.Iter.Position} {γ : Iris.GName}
  {k : Code} {vs : Stack} (checked : Library.Search.Matches p d δ) (site : s.attached d m)
  (span : Logic.Iter.Span m pos stop) (more : pos.index < stop.index) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p d.opRead [Value.ptr s.loc] m (s.token d γ pos) k vs
    (Logic.Indexed.retained m 1 (Value.loc pos.addr) [] (s.token d γ pos))

Theseus.Library.Search.CursorSite.compare {p : Program} {m : Memory} {d : Library.Search.Template}
  {δ : Library.Search.Symbols} {s u : Library.Search.CursorSite} {pos stop : Logic.Iter.Position} {γ : Iris.GName}
  {k : Code} {vs : Stack} (checked : Library.Search.Matches p d δ) (a : s.attached d m) (b : u.attached d m)
  (owner : pos.owner = stop.owner) (left : Logic.Iter.Valid m pos) (right : Logic.Iter.Valid m stop) (ne : Bool)
  (phase : Logic.Object.Ordinary k) (room : (m.blocks.size + if ne = true then 2 else 1) ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p (if ne = true then d.opNe else d.opEq) [Value.ptr s.loc, Value.loc u.loc] m
    iprop(s.token d γ pos ∗ u.token d γ stop) k vs (s.comparePost u d γ m pos stop ne)

Theseus.Library.Search.CursorSite.compare_self {p : Program} {m : Memory} {d : Library.Search.Template}
  {δ : Library.Search.Symbols} {s : Library.Search.CursorSite} {pos : Logic.Iter.Position} {γ : Iris.GName} {k : Code}
  {vs : Stack} (checked : Library.Search.Matches p d δ) (site : s.attached d m) (valid : Logic.Iter.Valid m pos)
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p d.opEq [Value.ptr s.loc, Value.loc s.loc] m (s.token d γ pos) k vs
    (Logic.Indexed.retained m 1 (boolean true) [] (s.token d γ pos))

Theseus.Library.Search.CursorSite.step {p : Program} {m : Memory} {d : Library.Search.Template}
  {δ : Library.Search.Symbols} {s : Library.Search.CursorSite} {pos stop : Logic.Iter.Position} {γ : Iris.GName}
  {k : Code} {vs : Stack} (checked : Library.Search.Matches p d δ) (site : s.attached d m)
  (span : Logic.Iter.Span m pos stop) (more : pos.index < stop.index) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p d.opInc [Value.ptr s.loc] m (s.token d γ pos) k vs (s.advanced d γ m pos stop)

Theseus.Library.Search.Traversal.run {p : Program} {d : Library.Search.Template} {n : Library.Search.Names}
  {mode : Library.Search.Mode} {key : Int} {I : Memory → Nat → List Int → Prop} {i : Nat} {xs : List Int} {m : Memory}
  {k : Code} {vs : Stack} (ops : Library.Search.Traversal p d n mode key I) (h : I m i xs)
  (room : m.blocks.size + mode.extra (4 * xs.length + 3) ≤ 2 ^ 31) (phase : Logic.Object.Ordinary k) :
  ∃ out,
    I out (i + Library.Search.seek key xs) (List.drop (Library.Search.seek key xs) xs) ∧
      out.blocks.size = m.blocks.size + mode.extra (Library.Search.tests key xs) ∧
        Logic.To p (State.live (Library.Search.Traversal.code d n mode ++ k) vs m) (State.live k vs out)

Theseus.Library.Search.tests_bound (key : Int) (xs : List Int) : Library.Search.tests key xs ≤ 4 * xs.length + 3

Theseus.Library.Search.tests_seek (key : Int) (xs : List Int) :
  Library.Search.tests key xs = 4 * Library.Search.seek key xs + if Library.Search.seek key xs = xs.length then 2 else 3

Theseus.Library.Search.Suffix.advance {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory} {i : Nat}
  {xs : List Int} {x : Int} (h : Library.Search.Suffix w m i (x :: xs)) : Library.Search.Suffix w m (i + 1) xs

Theseus.Library.Search.Inputs.address {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  (h : Library.Search.Inputs w m) : m.address (Value.loc w.base) = Except.ok (Value.ptr w.base)

Theseus.Library.Search.Bound.decay {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} (h : Library.Search.Bound w n m) (inputs : Library.Search.Inputs w m)
  (pos : String) : Logic.Eval p (Library.Search.Source.decay d n pos) m (Value.ptr w.base) m

Theseus.Library.Search.Bound.offset {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {id : String} {b : Block} {i : Nat} (h : Library.Search.Bound w n m)
  (inputs : Library.Search.Inputs w m) (obj : Library.Method.Direct m w.range b d.rangeName)
  (field : Library.Search.MemberAt m b id Ty.uint ↑i) (le : i ≤ w.owner.size) (pos fromPos : String) :
  Logic.Eval p (Library.Search.Source.endpoint d n pos fromPos id) m (Value.ptr (w.owner.addr i)) m

Theseus.Library.Search.Bound.result {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {i : Nat} {mode : Library.Search.Mode} (h : Library.Search.Bound w n m)
  (inputs : Library.Search.Inputs w m) (le : i ≤ w.owner.size)
  (read : Logic.Eval p (Library.Search.resultPtr d n mode) m (Value.ptr (w.owner.addr i)) m) :
  Logic.Eval p (Library.Search.Source.resultExpr d n mode) m (Value.num ↑i) m

Theseus.Library.Search.mismatch {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program} {m : Memory}
  {n : Library.Search.Names} {i : Nat} {x : Int} {xs : List Int} {mode : Library.Search.Mode}
  (h : Library.Search.Suffix w m i (x :: xs)) (bound : Library.Search.Bound w n m)
  (current :
    Library.Search.Query p (Library.Search.Source.current d n mode) m (Value.loc (w.owner.addr i))
      (Library.Method.padded m (mode.extra 1))) :
  Library.Search.Query p (Library.Search.Source.mismatch d n mode) m (boolean (x != w.key))
    (Library.Method.padded m (mode.extra 1))

Theseus.Library.Search.Query.compare {p : Program} {m out : Memory} {x y : Int} {info : Info} {l r : Expr}
  (first : Library.Search.Query p l m (Value.num x) out) (key : Logic.Eval p r m (Value.num y) m)
  (later : Logic.Eval p r out (Value.num y) out) (plan : callTree? l = none)
  (flat : ∀ (term : Scalar.Term), ¬Scalar.Form p r term) :
  Library.Search.Query p (Expr.binary info "!=" l r) m (boolean (x != y)) out

Theseus.Library.Search.launch {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program} {m : Memory}
  {n : Library.Search.Names} {mode : Library.Search.Mode} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (inputs : Library.Search.Inputs w m) (fresh : n.Fresh)
  (code : List.find? (fun x => x.name == d.fn mode) p.funcs = some (Library.Search.Source.algorithm d n mode))
  (hd : gather order stack = ([Value.loc w.base, Value.loc w.range], vs)) :
  Logic.To p (State.live (Instr.invoke i (d.fn mode) order :: k) stack m)
    (State.live (Library.Search.entry d n mode k) vs (Library.Search.params w n m).enter)

Theseus.Library.Search.return_value {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {mode : Library.Search.Mode} {k : Code} {vs : Stack} {j : Nat} {xs : List Int}
  (bound : Library.Search.Bound w n m) (suffix : Library.Search.Suffix w m j xs)
  (read : Logic.Eval p (Library.Search.resultPtr d n mode) m (Value.ptr (w.owner.addr j)) m) :
  Logic.To p (State.live (Library.Search.tail d n mode k) vs m)
    (State.live (Instr.leave :: Instr.jump Jump.ret :: Instr.endCall (d.fn mode) Ty.uint :: k) (Value.num ↑j :: vs) m)

Theseus.Library.Search.finish_call {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {mode : Library.Search.Mode} {k : Code} {vs : Stack} {count : Nat}
  {v : Value} :
  Logic.To p
    (State.live (Instr.jump Jump.ret :: Instr.endCall (d.fn mode) Ty.uint :: k) (v :: vs)
      (Library.Method.padded (Library.Search.params w n m) count))
    (State.live k (v :: vs) (Library.Method.padded m count))

Theseus.Library.Search.Mode.slots_le (mode : Library.Search.Mode) (key : Int) (xs : List Int) :
  mode.slots key xs ≤ mode.room xs.length

Theseus.Library.Search.Engine.traversal {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {mode : Library.Search.Mode} {F : Nat → Memory}
  (h : Library.Search.Engine p w n mode m F) :
  Library.Search.Traversal p d n mode w.key (Library.Search.Engine.invariant w m F)

Theseus.Library.Search.Engine.execute {d : Library.Search.Template} {w : Library.Search.Window d} {p : Program}
  {m : Memory} {n : Library.Search.Names} {mode : Library.Search.Mode} {F : Nat → Memory} {xs : List Int} {k : Code}
  {vs : Stack} (h : Library.Search.Engine p w n mode m F) (data : Library.Search.Suffix w m w.first xs)
  (space : m.blocks.size + mode.room xs.length ≤ 2 ^ 31) (phase : Logic.Object.Ordinary k) :
  Logic.To p (State.live (Library.Search.entry d n mode k) vs (Library.Search.params w n m).enter)
    (State.live k (Value.num ↑(w.first + Library.Search.seek w.key xs) :: vs)
      (Library.Method.padded m (mode.slots w.key xs)))

Theseus.Library.Search.Raw.start {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {k : Code} {vs : Stack} (fresh : n.Fresh)
  (inputs : Library.Search.Inputs w m) (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Library.Search.entry d n Library.Search.Mode.raw k) vs (Library.Search.params w n m).enter)
    (State.live
      (Library.Search.Traversal.code d n Library.Search.Mode.raw ++ Library.Search.tail d n Library.Search.Mode.raw k)
      vs (Library.Search.Raw.active w n m w.first))

Theseus.Library.Search.Raw.leave {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {i count : Nat} {k : Code} {vs : Stack} :
  Logic.To p (State.live (Instr.leave :: k) vs (Library.Method.padded (Library.Search.Raw.active w n m i) count))
    (State.live k vs (Library.Method.padded (Library.Search.params w n m) (2 + count)))

Theseus.Library.Search.Raw.increment {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {i count : Nat} (inputs : Library.Search.Inputs w m) (fresh : n.Fresh)
  (lt : i < w.last) :
  Library.Search.Query p (Library.Search.Source.step d n Library.Search.Mode.raw)
    (Library.Search.Raw.localAt w n m i count).enter (Value.loc (Library.Search.Raw.it m))
    (Library.Search.Raw.localAt w n m (i + 1) count).enter

Theseus.Library.Search.Raw.engine {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} (inputs : Library.Search.Inputs w m) (fresh : n.Fresh)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Library.Search.Engine p w n Library.Search.Mode.raw m (Library.Search.Raw.active w n m)

Theseus.Library.Search.Raw.run {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory} {p : Program}
  {k : Code} {vs : Stack} {info : Info} {δ : Library.Search.Symbols} {order : List Nat} {stack : Stack} {xs : List Int}
  (checked : Library.Search.Matches p d δ) (data : Library.Search.Suffix w m w.first xs)
  (hd : gather order stack = ([Value.loc w.base, Value.loc w.range], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke info (d.fn Library.Search.Mode.raw) order :: k) stack m)
    (State.live k (Value.num ↑(w.first + Library.Search.seek w.key xs) :: vs) (Library.Method.padded m 2))

Theseus.Library.LocalRetire.current {bs : Array (Option Block)} {b : Block} {n : Nat} :
  (Logic.Object.holes (bs.push (some b)) n)[bs.size]? = some (some b)

Theseus.Library.LocalRetire.clear {bs : Array (Option Block)} {b : Block} {n : Nat} :
  Array.setIfInBounds (Logic.Object.holes (bs.push (some b)) n) bs.size none = Logic.Object.holes bs (n + 1)

Theseus.Library.LocalRetire.release {bs : Array (Option Block)} {s : List Scope} {b : Block} {n : Nat}
  (plain : Library.Dynamic.Plain b) (auto : b.storage = Storage.auto) :
  Library.Method.release { blocks := Logic.Object.holes (bs.push (some b)) n, scopes := s } bs.size =
    { blocks := Logic.Object.holes bs (n + 1), scopes := s }
```

## Scopes, reclamation and vector removal

```lean
Theseus.Library.Method.leave_eq {m : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg} :
  (Library.Method.frame cls a arg m).leave = { blocks := Logic.Object.holes m.blocks arg.cost, scopes := m.scopes }

Theseus.Library.Reclaim.refl {m : Memory} {W : Nat → Prop} (rt : m.constantFloor = none) :
  Library.Reclaim m m 0 W fun x => False

Theseus.Library.Reclaim.write {m : Memory} {W : Nat → Prop} {a : Addr} {b : Block} {g : Nat} {t : Ty} {v : Value}
  (h : Logic.Indexed.Slot m a b g t Phase.live v) (next : Value) (ok : W a.block) :
  Library.Reclaim m (Logic.Indexed.put m a b next) 0 W fun x => False

Theseus.Library.Reclaim.mono {m out : Memory} {d : Nat} {W V E F : Nat → Prop} (h : Library.Reclaim m out d W E)
  (add : ∀ (j : Nat), W j → V j) (drop : ∀ (j : Nat), F j → E j) : Library.Reclaim m out d V F

Theseus.Library.Reclaim.trans {m mid out : Memory} {d n : Nat} {W E F : Nat → Prop} (h : Library.Reclaim m mid d W E)
  (next : Library.Reclaim mid out n W F) : Library.Reclaim m out (d + n) W fun j => E j ∨ F j

Theseus.Library.Reclaim.then_write {m mid : Memory} {d : Nat} {W E : Nat → Prop} {a : Addr} {b : Block} {g : Nat}
  {t : Ty} {v : Value} (h : Library.Reclaim m mid d W E) (slot : Logic.Indexed.Slot mid a b g t Phase.live v)
  (next : Value) (ok : W a.block) : Library.Reclaim m (Logic.Indexed.put mid a b next) d W E

Theseus.Library.Reclaim.block {m out : Memory} {d : Nat} {W E : Nat → Prop} {p : Program} {k : Code} {vs : Stack}
  (h : Library.Reclaim m.enter out d W E) (rt : m.constantFloor = none) :
  Logic.To p (State.live (Instr.leave :: k) vs out) (State.live k vs { blocks := out.blocks, scopes := m.scopes }) ∧
    Library.Reclaim m { blocks := out.blocks, scopes := m.scopes } d W E

Theseus.Library.Method.finish_call {m out : Memory} {d : Nat} {W E : Nat → Prop} {cls fn : String} {a : Addr}
  {p : Program} {k : Code} {vs : Stack}
  (h : Library.Reclaim (Library.Method.body cls a Library.Method.Arg.none m) out d W E) (outside : ¬W m.blocks.size)
  (notMain : fn ≠ "main") :
  Logic.To p (State.live (Instr.leave :: Instr.endCall fn Ty.void :: Instr.barrier :: k) vs out)
    (State.live k (Value.unit :: vs) (Library.Method.restored m out))

Theseus.Library.Method.restored_change {m out : Memory} {d : Nat} {W E : Nat → Prop} {cls : String} {a : Addr}
  (h : Library.Reclaim (Library.Method.body cls a Library.Method.Arg.none m) out d W E) (rt : m.constantFloor = none) :
  Library.Reclaim m (Library.Method.restored m out) (d + 1) W E

Theseus.Library.Mini.State.Borrow.kept {q : Library.Mini.State} {x y : Library.Mini.Item} {i : Nat}
  (borrow : (q.push x).Borrow i y) (lt : i < q.size) : q.Borrow i y

Theseus.Library.Mini.State.removed {q : Library.Mini.State} {x : Library.Mini.Item} (h : (q.push x).Legal) (i : Nat)
  (y : Library.Mini.Item) : q.Borrow i y → y.loc ≠ x.loc

Theseus.Library.Mini.counted_legal {b : Library.Mini.Budget} (ok : b.Legal) (xs : List Library.Mini.Item) :
  (Library.Mini.counted b xs).Legal

Theseus.Library.Mini.releases_once {xs : List Library.Mini.Item} (sep : Library.Mini.separated xs) :
  List.Nodup (Library.Mini.releases xs)

Theseus.Library.Mini.State.Legal.fresh {q : Library.Mini.State} {x : Library.Mini.Item} {j : Nat} (h : (q.push x).Legal)
  (hit : x.owns j) : ¬Library.Mini.inside q.items j

Theseus.Library.Mini.Ready.build {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (v : Library.Mini.VectorAt m s q phase) (plan : Library.Mini.PlanLayout m q.plan)
  (table : Library.Mini.Backing m q.table q.items q.cap)
  (items : ∀ (x : Library.Mini.Item), x ∈ q.items → Library.Mini.ItemAt m q.plan x) (legal : q.Legal)
  (external : ∀ (j : Nat), q.owns s j → ¬q.plan.owns j) (distinct : ∀ (j : Nat), s.owns j → ¬q.dynamic j) :
  Library.Mini.Ready m s q phase

Theseus.Library.Mini.Ready.reduce {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {phase : Phase} (h : Library.Mini.Ready m s (q.push x) phase)
  (v : Library.Mini.VectorAt out s q phase) (plan : Library.Mini.PlanLayout out q.plan)
  (table : Library.Mini.Backing out q.table q.items q.cap)
  (items : ∀ (y : Library.Mini.Item), y ∈ q.items → Library.Mini.ItemAt out q.plan y) : Library.Mini.Ready out s q phase

Theseus.Library.Mini.Pop.effect {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {phase : Phase} (h : Library.Mini.Ready m s (q.push x) phase) :
  Library.Reclaim m (Library.Mini.Pop.lower m s q x) 0 (fun j => s.count.block = j) fun x => False

Theseus.Library.Mini.Pop.unbind {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {phase : Phase} {p : Program} {t : Block} (v : Library.Mini.VectorAt m s q phase)
  (ctx : Library.Mini.Context m s (q.push x)) (tab : Library.Mini.LiveTable m q.table t (q.items ++ [x]) q.cap) :
  Logic.Exec p Library.Mini.Source.resetLast m (Library.Mini.Pop.reset m q t)

Theseus.Library.Mini.Pop.completed {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {phase : Phase} {t : Block}
  (h : Library.Mini.Ready m s (q.push x) phase) (v : Library.Mini.VectorAt out s q phase)
  (tab : Library.Mini.LiveTable out q.table t (q.items ++ [x]) q.cap) (plan : Library.Mini.PlanAt out q.plan b)
  (change : Library.Reclaim m out 1 (Library.Mini.Pop.during s q x) x.owns) :
  have result := Library.Mini.Pop.reset out q t;
  Library.Reclaim m result 1 ((q.push x).touches s) x.owns ∧
    Library.Mini.Ready result s q phase ∧ Library.Mini.PlanAt result q.plan b

Theseus.Library.Mini.Pop.body {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s (q.push x) phase)
  (ctx : Library.Mini.Context m s (q.push x)) (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (List.map Instr.exec Library.Mini.Source.popBody ++ k) vs m) (State.live k vs out)
        [x.entry] ∧
      Library.Reclaim m out 1 ((q.push x).touches s) x.owns ∧
        Library.Mini.Ready out s q phase ∧ Library.Mini.PlanAt out q.plan b.record

Theseus.Library.Mini.pop {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s (q.push x) phase)
  (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (ok : phase = Phase.live ∨ phase = Phase.destroying)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (dispatch : dispatchPhase m (Value.loc s.loc) k = Value.loc s.loc)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.invoke i Library.Mini.popName order :: k) stack m)
        (State.live k (Value.unit :: vs) out) [x.entry] ∧
      Library.Reclaim m out 2 ((q.push x).touches s) x.owns ∧
        Library.Mini.Ready out s q phase ∧ Library.Mini.PlanAt out q.plan b.record

Theseus.Library.Mini.Clear.iteration {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s (q.push x) phase)
  (ctx : Library.Mini.Context m s (q.push x)) (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (ok : phase = Phase.live ∨ phase = Phase.destroying) (dispatch : Library.Mini.Dispatch s phase k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.exec Library.Mini.Source.iteration :: Library.Mini.Clear.again :: k) vs m)
        (State.live (Library.Mini.Clear.test ++ k) vs out) [x.entry] ∧
      Library.Reclaim m out 2 ((q.push x).touches s) x.owns ∧
        Library.Mini.Ready out s q phase ∧ Library.Mini.PlanAt out q.plan b.record

Theseus.Library.Mini.Clear.loop {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q phase) (ctx : Library.Mini.Context m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : phase = Phase.live ∨ phase = Phase.destroying) (dispatch : Library.Mini.Dispatch s phase k)
  (room : m.blocks.size + 2 * q.size ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Library.Mini.Clear.test ++ k) vs m) (State.live k vs out)
        (Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size) (q.touches s) (Library.Mini.inside q.items) ∧
        Library.Mini.Ready out s q.cleared phase ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.clear {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q phase)
  (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (ok : phase = Phase.live ∨ phase = Phase.destroying)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (dispatch : Library.Mini.Dispatch s phase k)
  (room : m.blocks.size + 2 * q.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.invoke i Library.Mini.clearName order :: k) stack m)
        (State.live k (Value.unit :: vs) out) (Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size + 1) (q.touches s) (Library.Mini.inside q.items) ∧
        Library.Mini.Ready out s q.cleared phase ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Ready.pop_exact {s : Library.Mini.Site} {q : Library.Mini.State} {m out : Memory} {phase : Phase}
  {cost j : Nat} {x : Library.Mini.Item} (h : Library.Mini.Ready m s (q.push x) phase)
  (next : Library.Mini.Ready out s q phase) (step : Library.Reclaim m out cost ((q.push x).touches s) x.owns) :
  Library.Mini.Occupied m j ∧ out.blocks[j]? = some none ↔ x.owns j

Theseus.Library.Mini.Ready.clear_exact {s : Library.Mini.Site} {q : Library.Mini.State} {m out : Memory} {phase : Phase}
  {cost j : Nat} (h : Library.Mini.Ready m s q phase) (next : Library.Mini.Ready out s q.cleared phase)
  (step : Library.Reclaim m out cost (q.touches s) (Library.Mini.inside q.items)) :
  Library.Mini.Occupied m j ∧ out.blocks[j]? = some none ↔ Library.Mini.inside q.items j

Theseus.Library.Mini.usingPlan.read {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {γ : Iris.GName} (v : Library.Mini.Layout m s q) (p : Library.Mini.PlanLayout m q.plan) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b ⊢
    ⌜Library.Mini.Ready m s q ∧ Library.Mini.PlanAt m q.plan b⌝

Theseus.Library.Mini.usingPlan.exchange {m out : Memory} {s : Library.Mini.Site} {q next : Library.Mini.State}
  {b c : Library.Mini.Budget} {γ : Iris.GName} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (after : Library.Mini.Ready out s next) (charged : Library.Mini.PlanAt out next.plan c)
  (source : ∀ (j : Nat), next.touches s j → q.touches s j ∨ m.blocks.size ≤ j)
  (keep : ∀ (j : Nat), j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s next c)

Theseus.Library.Mini.usingPlan.retire {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b c : Library.Mini.Budget} {γ : Iris.GName} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (charged : Library.Mini.PlanAt out q.plan c)
  (keep : ∀ (j : Nat), j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.budget γ q.plan c)

Theseus.Library.Mini.Remove.use {p : Program} {v : Library.Mini.View} {pv : Library.Mini.PlanView} {fn : String}
  {q next : Library.Mini.State} {xs : List Library.Mini.Item} {cost : Nat} {γ : Iris.GName} {m : Memory}
  {s : Library.Mini.Site} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {i : Info} {self : Expr}
  {R : Logic.Assertion} {w : Logic.Word} {Φ : Logic.Post} (spec : Library.Mini.Remove p v pv fn q next xs cost)
  (live : v.live s q m) (plan : pv.live q.plan m) (legal : b.Legal) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + cost ≤ 2 ^ 31) (receiver : Logic.Eval p self m (Value.ptr s.loc) m)
  (continueWith :
    ∀ (out : Memory),
      v.live s next out →
        pv.live next.plan out →
          Library.Reclaim m out cost (q.touches s) (Library.Mini.inside xs) →
            Library.Mini.Expired m out (Library.Mini.inside xs) →
              List.Nodup (Library.Mini.releases xs) →
                Logic.Indexed.heap γ out ∗ Library.Mini.usingPlan v pv γ s next (Library.Mini.counted b xs) ∗ R ⊢
                  Logic.wp p (State.live k (Value.unit :: vs) out) (w ++ Library.Mini.releases xs) Φ) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan v pv γ s q b ∗ R ⊢
    Logic.wp p (State.live (Instr.eval (Expr.call i fn [self]) :: k) vs m) w Φ

Theseus.Library.Mini.Remove.apply {p : Program} {v : Library.Mini.View} {pv : Library.Mini.PlanView} {fn : String}
  {q next : Library.Mini.State} {xs : List Library.Mini.Item} {cost : Nat} {γ : Iris.GName} {m : Memory}
  {s : Library.Mini.Site} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {i : Info} {self : Expr}
  (spec : Library.Mini.Remove p v pv fn q next xs cost) (live : v.live s q m) (plan : pv.live q.plan m)
  (legal : b.Legal) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + cost ≤ 2 ^ 31)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i fn [self]) :: k) vs m) m
    (Library.Mini.usingPlan v pv γ s q b) k vs (Library.Mini.removed v pv γ m s q next b xs cost)

Theseus.Library.Mini.removals {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Removals p Library.Mini.concrete Library.Mini.concretePlan
```

## Construction, copy and failed allocation cleanup

```lean
Theseus.Library.Mini.Tracked.Build.start {f : Library.Mini.Tracked.Build} {p : Program} (nz : f.x.root ≠ 0)
  (space : f.x.root + 3 ≤ 2 ^ 31) :
  (f.m none).enter.beginRecord Library.Mini.Source.trackedRecord.fields (some Library.Mini.trackedTy) p.records =
    Except.ok (f.started, Value.loc f.x.loc)

Theseus.Library.Mini.Tracked.Build.frame_prior {place : Library.Mini.Tracked.Placement}
  {f : Library.Mini.Tracked.Build place} {o : Library.Mini.Tracked.Origin} (n j : Nat) (lt : j < f.m.blocks.size) :
  (f.frame o n).blocks[j]? = f.m.blocks[j]?

Theseus.Library.Mini.Tracked.Build.root {place : Library.Mini.Tracked.Placement} {f : Library.Mini.Tracked.Build place}
  {o : Library.Mini.Tracked.Origin} (n : Nat) (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
  Library.Method.Direct (f.frame o n) f.x.loc f.building Library.Mini.trackedCls

Theseus.Library.Mini.Tracked.Build.write_value {place : Library.Mini.Tracked.Placement}
  {f : Library.Mini.Tracked.Build place} {o : Library.Mini.Tracked.Origin} (nz : f.x.root ≠ 0)
  (rt : f.m.constantFloor = none) :
  (f.frame o 0).initField (Value.loc f.x.loc) Library.Mini.Source.value (Value.num f.value) = Except.ok (f.frame o 1)

Theseus.Library.Mini.Tracked.Build.write_plan {place : Library.Mini.Tracked.Placement}
  {f : Library.Mini.Tracked.Build place} {o : Library.Mini.Tracked.Origin} (nz : f.x.root ≠ 0)
  (rt : f.m.constantFloor = none) :
  (f.frame o 1).initField (Value.loc f.x.loc) Library.Mini.Source.itemPlan (Value.ptr f.q.loc) = Except.ok (f.frame o 2)

Theseus.Library.Mini.Tracked.Build.ref_fields {p : Program} {src : Library.Mini.Item} {id : String}
  {place : Library.Mini.Tracked.Placement} {f : Library.Mini.Tracked.Build place}
  (h : Library.Mini.Tracked.Members f.m f.q src) (v : f.value = src.value) (nz : f.x.root ≠ 0) (ne : id ≠ "this")
  (left right : String) :
  Logic.Exec p
      (Stmt.fieldInit Library.Mini.Source.value (Library.Mini.Source.sourceLoad left id Library.Mini.Source.value))
      (f.frame (Library.Mini.Tracked.Origin.ref id src) 0) (f.frame (Library.Mini.Tracked.Origin.ref id src) 1) ∧
    Logic.Exec p
      (Stmt.fieldInit Library.Mini.Source.itemPlan
        (Library.Mini.Source.sourceLoad right id Library.Mini.Source.itemPlan))
      (f.frame (Library.Mini.Tracked.Origin.ref id src) 1) (f.frame (Library.Mini.Tracked.Origin.ref id src) 2)

Theseus.Library.Mini.Tracked.Build.direct_fields {p : Program} {b : Library.Mini.Budget}
  {place : Library.Mini.Tracked.Placement} {f : Library.Mini.Tracked.Build place}
  (plan : Library.Mini.PlanAt f.m f.q b) :
  Logic.Exec p Library.Mini.Source.trackedCtor.body (f.frame Library.Mini.Tracked.Origin.direct 0)
    (f.frame Library.Mini.Tracked.Origin.direct 2)

Theseus.Library.Mini.Tracked.Build.fresh_members {place : Library.Mini.Tracked.Placement}
  {f : Library.Mini.Tracked.Build place} (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
  Library.Mini.Tracked.Members (f.stage 2) f.q f.x

Theseus.Library.Mini.Tracked.Build.copy_start {p : Program} {f : Library.Mini.Tracked.Build} {k : Code} {vs : Stack}
  {i : Info} {e : Expr} {s : String} {src : Library.Mini.Item} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (srcAt : Library.Mini.Tracked.Members (f.m none) (f.q none) src) (room : f.x.root + 4 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := s } Library.Mini.trackedCopyName
            [e]) ::
        Instr.heapObject i :: k)
      vs (f.m none).enter)
    (State.live (Instr.exec Library.Mini.Source.trackedCopy.body :: f.endCopy i k) vs
      (f.frame (Library.Mini.Tracked.Origin.ref "d7" src) 0))

Theseus.Library.Mini.Tracked.Build.direct_start {p : Program} {f : Library.Mini.Tracked.Build} {k : Code} {vs : Stack}
  {i : Info} {e : Expr} {s : String} {b : Library.Mini.Budget} {arg : Expr}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (room : f.x.root + 5 ≤ 2 ^ 31) (read : Logic.Eval p e (f.m none).enter (Value.num (f.value none)) (f.m none).enter)
  (ref : Logic.Eval p arg (f.m none).enter (Value.loc (f.q none).loc) (f.m none).enter) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := s } Library.Mini.trackedCtorName
            [e, arg]) ::
        Instr.heapObject i :: k)
      vs (f.m none).enter)
    (State.live (Instr.exec Library.Mini.Source.trackedCtor.body :: f.endDirect i k) vs
      (f.frame Library.Mini.Tracked.Origin.direct 0))

Theseus.Library.Mini.Tracked.Build.direct_entry {p : Program} {f : Library.Mini.Tracked.Build} {k : Code} {vs : Stack}
  {i : Info} {b : Library.Mini.Budget} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) (room : f.x.root + 5 ≤ 2 ^ 31) :
  enterFunction p Library.Mini.trackedCtorName [Value.ptr f.x.loc, Value.num (f.value none), Value.loc (f.q none).loc]
      (Instr.drop :: f.publish i k) vs f.started =
    Except.ok
      (State.live (Instr.exec Library.Mini.Source.trackedCtor.body :: f.endDirect i k) vs
        (f.frame Library.Mini.Tracked.Origin.direct 0))

Theseus.Library.Mini.Tracked.Build.register (f : Library.Mini.Tracked.Build) {count : Nat} :
  (f.complete count).onExit Library.Mini.trackedDtorName (Value.loc f.x.loc) = f.registered count

Theseus.Library.Mini.Tracked.Build.transfer {f : Library.Mini.Tracked.Build} {count : Nat} (nz : f.x.root ≠ 0) :
  (f.registered count).toHeap (Value.loc f.x.loc) = Except.ok ((f.allocated count).enter, Value.ptr f.x.loc)

Theseus.Library.Mini.Tracked.Build.new_value {p : Program} {f : Library.Mini.Tracked.Build} {e arg : Expr}
  {s t : String} {b : Library.Mini.Budget} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) (room : f.x.root + 5 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.num (f.value none)) (f.m none).enter)
  (ref : Logic.Eval p arg (f.m none).enter (Value.loc (f.q none).loc) (f.m none).enter) :
  Logic.Eval p
    (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
      (some
        (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t } Library.Mini.trackedCtorName
          [e, arg])))
    (f.m none).enter (Value.ptr f.x.loc) f.allocated.enter

Theseus.Library.Mini.Tracked.Build.ready {f : Library.Mini.Tracked.Build} (nz : f.x.root ≠ 0)
  (rt : (f.m none).constantFloor = none) (count : Nat := 2) : Library.Mini.ItemAt (f.allocated count) (f.q none) f.x

Theseus.Library.Mini.Tracked.Build.check {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {k : Code} {vs : Stack} {s t : String} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (h : Library.Mini.Tracked.Members (f.m none) (f.q none) src) (v : f.value none = src.value)
  (room : f.x.root + 4 ≤ 2 ^ 31) (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
            (some
              (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t }
                Library.Mini.trackedCopyName [e]))) ::
        k)
      vs (f.m none).enter)
    (State.live
      (Instr.invoke (Library.Mini.Source.info "27:5" Ty.void) Library.Mini.copyName [0] ::
        f.tail { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } k)
      (Value.ptr (f.q none).loc :: vs) (f.inside src))

Theseus.Library.Mini.Tracked.Build.adjusted_inside {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {b : Library.Mini.Budget} (h : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Library.Mini.Charge.copy.updated (f.inside src) (f.q none) b = (f.adjusted b).inside src

Theseus.Library.Mini.Tracked.Build.new_copy {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {k : Code} {vs : Stack} {s t : String} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (h : Library.Mini.Tracked.Members (f.m none) (f.q none) src) (v : f.value none = src.value) (ok : b.Legal)
  (available : b.copies ≠ 0) (room : (f.m none).blocks.size + 5 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) (ordinary : Logic.Object.Ordinary k) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
            (some
              (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t }
                Library.Mini.trackedCopyName [e]))) ::
        k)
      vs (f.m none).enter)
    (State.live k (Value.ptr f.x.loc :: vs) (f.adjusted b).allocated.enter)

Theseus.Library.Mini.Tracked.Build.copy_post {f : Library.Mini.Tracked.Build} {b : Library.Mini.Budget}
  (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Library.Mini.PlanAt (f.adjusted b).allocated.enter (f.q none) (b.spend Library.Mini.Charge.copy) ∧
    Library.Mini.ItemAt (f.adjusted b).allocated.enter (f.q none) f.x ∧
      (f.adjusted b).allocated.blocks.size = (f.m none).blocks.size + 5 ∧
        ∀ (j : Nat), ¬(f.q none).owns j → Library.Mini.Kept (f.m none) (f.adjusted b).allocated.enter j

Theseus.Library.Mini.Tracked.Build.unwind {p : Program} {f : Library.Mini.Tracked.Build} {i : Info}
  {src : Library.Mini.Item} {k : Code} {vs : Stack} :
  Logic.To p
    (State.live (Instr.propagate f.ex :: f.tail i k) vs
      (Library.Dynamic.install (Library.Method.padded (f.inside src) 1) (Library.Dynamic.Rollback.errorBlock 72)))
    (State.live (Instr.destroyMembers (Value.loc f.x.loc) :: Instr.propagate f.ex :: Instr.heapObject i :: k) vs
      f.aborted)

Theseus.Library.Mini.Tracked.Build.abandon {p : Program} {f : Library.Mini.Tracked.Build} {k : Code} {vs : Stack} :
  Logic.To p (State.live (Instr.destroyMembers (Value.loc f.x.loc) :: k) vs f.aborted) (State.live k vs f.freed)

Theseus.Library.Mini.Tracked.Build.retired (f : Library.Mini.Tracked.Build) :
  f.freed =
    have __src := f.failed;
    { blocks := __src.blocks, scopes := f.owned :: (f.m none).scopes }

Theseus.Library.Mini.Tracked.Build.leave_failed (f : Library.Mini.Tracked.Build) : f.freed.leave = f.failed

Theseus.Library.Mini.Tracked.Build.new_failed {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {k : Code} {vs : Stack} {s t : String} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (h : Library.Mini.Tracked.Members (f.m none) (f.q none) src) (v : f.value none = src.value) (zero : b.copies = 0)
  (room : (f.m none).blocks.size + 6 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) (ordinary : Logic.Object.Ordinary k)
  (safe : escapesCleanup f.ex k = false) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
            (some
              (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t }
                Library.Mini.trackedCopyName [e]))) ::
        k)
      vs (f.m none).enter)
    (State.live
      (Instr.propagate f.ex :: Instr.heapObject { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } :: k) vs
      f.freed)

Theseus.Library.Mini.Tracked.Build.failed_scope {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {k rest : Code} {vs : Stack} {s t : String} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt (f.m none) (f.q none) b)
  (h : Library.Mini.Tracked.Members (f.m none) (f.q none) src) (v : f.value none = src.value) (zero : b.copies = 0)
  (room : (f.m none).blocks.size + 6 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) (ordinary : Logic.Object.Ordinary k)
  (safe : escapesCleanup f.ex k = false) (next : nextUnwind f.ex k = UnwindTarget.cleanup [Instr.leave] rest) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
            (some
              (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t }
                Library.Mini.trackedCopyName [e]))) ::
        k)
      vs (f.m none).enter)
    (State.live (Instr.propagate f.ex :: rest) vs f.failed)

Theseus.Library.Mini.Tracked.Build.new_slots (f : Library.Mini.Tracked.Build) {j : Nat}
  (lo : (f.m none).blocks.size + 3 ≤ j) (hi : j < f.allocated.blocks.size) : f.allocated.blocks[j]? = some none

Theseus.Library.Mini.Tracked.Build.issue {γ : Iris.GName} {f : Library.Mini.Tracked.Build} {b : Library.Mini.Budget}
  (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Logic.Indexed.heap γ (f.m none).enter ⊢
    |==> (Logic.Indexed.heap γ f.allocated.enter ∗ Library.Mini.item γ (f.q none) f.x)

Theseus.Library.Mini.Tracked.Build.publish_direct {γ : Iris.GName} {f : Library.Mini.Tracked.Build}
  {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Logic.Indexed.heap γ (f.m none).enter ∗ Library.Mini.budget γ (f.q none) b ⊢
    |==>
      (Logic.Indexed.heap γ f.allocated.enter ∗
        Library.Mini.Tracked.created γ Library.Mini.Tracked.concrete Library.Mini.concretePlan (f.m none) (f.q none)
          (f.value none) b (Logic.Exit.value (Value.ptr f.x.loc)) f.allocated.enter [])

Theseus.Library.Mini.Tracked.Build.publish_copy {γ : Iris.GName} {f : Library.Mini.Tracked.Build}
  {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Logic.Indexed.heap γ (f.m none).enter ∗ Library.Mini.budget γ (f.q none) b ⊢
    |==>
      (Logic.Indexed.heap γ (f.adjusted b).allocated.enter ∗
        Library.Mini.Tracked.created γ Library.Mini.Tracked.concrete Library.Mini.concretePlan (f.m none) (f.q none)
          (f.value none) (b.spend Library.Mini.Charge.copy) (Logic.Exit.value (Value.ptr f.x.loc))
          (f.adjusted b).allocated.enter [])

Theseus.Library.Mini.Tracked.Build.publish_failure {γ : Iris.GName} {f : Library.Mini.Tracked.Build}
  {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt (f.m none) (f.q none) b) :
  Logic.Indexed.heap γ (f.m none).enter ∗ Library.Mini.budget γ (f.q none) b ⊢
    |==>
      (Logic.Indexed.heap γ f.failed ∗
        Library.Mini.Tracked.failure γ Library.Mini.concretePlan (f.m none) (f.q none) b (Logic.Exit.raised f.ex)
          f.failed [])

Theseus.Library.Mini.Tracked.create_rule {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Tracked.Create p Library.Mini.Tracked.concrete Library.Mini.concretePlan Library.Mini.Tracked.Members

Theseus.Library.Mini.Tracked.restored_dead {m : Memory} {j : Nat} (lo : m.blocks.size ≤ j)
  (hi : j < m.blocks.size + 5) : (Library.Mini.Tracked.restored m).blocks[j]? = some none

Theseus.Library.Mini.Tracked.restored_old {m : Memory} {j : Nat} (lt : j < m.blocks.size) :
  (Library.Mini.Tracked.restored m).blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Tracked.restored_source {m : Memory} {q : Library.Mini.Plan} {src : Library.Mini.Item}
  (h : Library.Mini.Tracked.Members m q src) : Library.Mini.Tracked.Members (Library.Mini.Tracked.restored m) q src
```

## Automatic records and shared search specialization

```lean
Theseus.Library.LocalAggregate.Site.reserve {s : Library.LocalAggregate.Site} (room : s.bs.size < 2 ^ 31) :
  s.before.reserveLocal s.binding = Except.ok (s.destination, s.loc)

Theseus.Library.LocalAggregate.Site.start {s : Library.LocalAggregate.Site} {p : Program} {i : Info} {fs : List Param}
  {args : List Expr} {k : Code} {vs : Stack} {mid : Memory} (room : s.bs.size < 2 ^ 31) (ty : i.ty = Ty.record s.cls)
  (decl : List.find? (fun x => x.name == s.cls) p.records = some (s.object fs))
  (prepare :
    s.destination.beginRecord fs (some (Ty.record s.cls)) p.records none none false (some s.loc) =
      Except.ok (mid, Value.loc s.loc))
  (rows : rowSetup i (Value.loc s.loc) fs mid = Except.ok []) (full : args.length = fs.length) :
  Logic.To p
    (State.live (Instr.exec (Stmt.seq [Stmt.decl s.binding (Expr.aggregate i AggregateForm.braces args)]) :: k) vs
      s.before)
    (State.live (explicitElements (Value.loc s.loc) fs args ++ Instr.register "" (Value.loc s.loc) :: s.tail i k) vs
      mid)

Theseus.Library.LocalAggregate.Site.field {s : Library.LocalAggregate.Site} {p : Program} {k : Code} {vs : Stack}
  {m mid out : Memory} {e : Expr} {v : Value} {t : Ty} {id : String} (arg : Logic.Eval p e m v mid)
  (ty : Memory.scalarElement t = true)
  (simple :
    ∀ (k : Code) (vs : Stack),
      evalField (some (Value.loc s.loc)) { id := id, ty := t } e k vs m =
        State.live (Instr.eval e :: Instr.initField e.info (some (Value.loc s.loc)) { id := id, ty := t } :: k) vs m)
  (write : mid.initField (Value.loc s.loc) { id := id, ty := t } v = Except.ok out) :
  Logic.To p (State.live (Instr.evalField (some (Value.loc s.loc)) { id := id, ty := t } e :: k) vs m)
    (State.live k vs out)

Theseus.Library.LocalAggregate.Site.finish {s : Library.LocalAggregate.Site} {p : Program} {i : Info} {k : Code}
  {vs : Stack} {mid out : Memory} (publish : mid.onExit "" (Value.loc s.loc) = out)
  (live : out.phaseAt s.loc.block = some Phase.live) :
  Logic.To p (State.live (Instr.register "" (Value.loc s.loc) :: s.tail i k) vs mid) (State.live k vs out)

Theseus.Library.LocalAggregate.destroy {p : Program} {m : Memory} {b : Block} {a : Addr} {k : Code} {vs : Stack}
  {cls : String} (nz : a.block ≠ 0) (base : a.index = 0) (owed : b.owedAt = none)
  (present : m.blocks[a.block]? = some (some b)) (ty : b.ty = some (Ty.record cls)) (live : b.phase = Phase.live)
  (simple : b.elements = none) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc a) :: k) vs m)
    (State.live (Instr.destroyMembers (Value.loc a) :: k) vs
      (Library.OneField.replace m a.block
        { storage := b.storage, phase := Phase.destroying, localDecl := b.localDecl, owedAt := b.owedAt,
          generation := b.generation, ty := b.ty, size := b.size, fill := b.fill, cells := b.cells,
          scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
          destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
          arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
          zeroed := b.zeroed }))

Theseus.Library.OneField.automatic {p : Program} {m : Memory} {k : Code} {vs : Stack} {s : Library.OneField.Site}
  {t : Ty} {v : Value} (nz : s.root ≠ 0) (before : s.root < s.member)
  (header : m.blocks[s.root]? = some (some (s.header Phase.live)))
  (field : m.blocks[s.member]? = some (some (Library.OneField.member s.root 0 t v)))
  (scalar : Memory.scalarElement t = true) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc s.loc) :: k) vs m)
    (State.live k vs (Library.OneField.retired (Library.OneField.ending m s) s t v))

Theseus.Logic.Indexed.Invocation.template2 {γ : Iris.GName} {p : Program} {name : String} {m : Memory}
  {P : Logic.Assertion} {k : Code} {vs : Stack} {Q : Logic.Ensures} {i : Info} {a b : Expr} {x y : Value}
  (invoke : Logic.Indexed.Invocation γ p name [x, y] m P k vs Q) (left : Logic.Eval p a m x m)
  (right : Logic.Eval p b m y m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.specialization i name [a, b]) :: k) vs m) m P k vs Q

Theseus.Logic.Iter.borrow.slots {m : Memory} {p : Logic.Iter.Position} {γ : Iris.GName} {xs : List Value} :
  Logic.Indexed.heap γ m ∗ Logic.Iter.borrow γ p xs ⊢
    ⌜∀ (i : Nat) (x : Value),
        xs[i]? = some x →
          ∃ b, Logic.Indexed.Slot m (p.owner.addr (p.index + i)) b p.owner.generation p.owner.ty Phase.live x⌝

Theseus.Logic.Indexed.Automatic.Site.typed_execute {s : Logic.Indexed.Automatic.Site} {xs : List Int} {p : Program}
  {loc : String} {pos : Nat → String} {t : Ty} (number : t = Ty.int ∨ t = Ty.uint) (nz : s.blocks.size ≠ 0)
  (room : s.blocks.size < 2 ^ 31) (size : xs.length < 2 ^ 32) (positive : 0 < xs.length)
  (fits :
    ∀ (z : Int), z ∈ xs → ∀ (atLoc : String), literal { ty := t, cat := Cat.prvalue, atLoc := atLoc } z = Value.num z) :
  Logic.Exec p (Logic.Indexed.Automatic.Site.statement s.id loc pos xs t) s.before (s.after xs t)

Theseus.Logic.Indexed.Automatic.Site.typed_slot {s : Logic.Indexed.Automatic.Site} {x : Int} {xs : List Int} {i : Nat}
  {t : Ty} (number : t = Ty.int ∨ t = Ty.uint) (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
  (h : xs[i]? = some x) :
  Logic.Indexed.Slot (s.after xs t) { block := s.blocks.size, index := i } (Logic.Indexed.Automatic.Site.result xs t) 0
    t Phase.live (Value.num x)

Theseus.Logic.Indexed.Automatic.Site.typed_allocation {s : Logic.Indexed.Automatic.Site} {t : Ty}
  (nz : s.blocks.size ≠ 0) (xs : List Int) :
  Logic.Indexed.Allocation (s.after xs t) s.blocks.size (Logic.Indexed.Automatic.Site.result xs t) Storage.auto t
    xs.length

Theseus.Library.Search.Frame.declare {f : Library.Search.Frame} {d : Library.Search.Template} {p : Program}
  {δ : Library.Search.Symbols} {i h : Info} {a : Addr} {e : Expr} {tag : String}
  (checked : Library.Search.Matches p d δ) (layout : Library.Search.Layout d) (nz : f.bs.size ≠ 0)
  (room : f.bs.size + 2 ≤ 2 ^ 31) (ty : i.ty = d.cursorTy)
  (arg : Logic.Eval p (Expr.cast h tag e) (f.started d) (Value.ptr a) (f.started d)) :
  Logic.Exec p
    (Library.Search.Source.declare f.id d.cursorTy (Expr.aggregate i AggregateForm.braces [Expr.cast h tag e]))
    (f.site d).before (f.after d a)

Theseus.Library.Search.Frame.cursorAt {f : Library.Search.Frame} {d : Library.Search.Template}
  {pos : Logic.Iter.Position} (nz : f.bs.size ≠ 0) (rt : (f.after d pos.addr).constantFloor = none)
  (scalar : pos.owner.ty = d.elem) (extent : pos.owner.size = d.capacity) :
  Library.Search.CursorAt (f.after d pos.addr) d f.cursor pos ((f.shape d).header Phase.live) (f.ptrValue d pos.addr)

Theseus.Library.Search.Frame.cleanup {f : Library.Search.Frame} {d : Library.Search.Template} {a : Addr}
  {scopes : List Scope} {count : Nat} {p : Program} {k : Code} {vs : Stack} (nz : f.bs.size ≠ 0) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc f.cursor.loc) :: k) vs (f.beforeDrop d a count scopes))
    (State.live k vs { blocks := Logic.Object.holes f.bs (count + 2), scopes := scopes })

Theseus.Library.Search.Objects.start {d : Library.Search.Template} {w : Library.Search.Window d}
  {n : Library.Search.Names} {m : Memory} {p : Program} {δ : Library.Search.Symbols} {k : Code} {vs : Stack}
  (checked : Library.Search.Matches p d δ) (layout : Library.Search.Layout d) (fresh : n.Fresh)
  (inputs : Library.Search.Inputs w m) (space : m.blocks.size + 4 ≤ 2 ^ 31) :
  Logic.To p (State.live (Library.Search.entry d n Library.Search.Mode.object k) vs (Library.Search.params w n m).enter)
    (State.live
      (Library.Search.Traversal.code d n Library.Search.Mode.object ++
        Library.Search.tail d n Library.Search.Mode.object k)
      vs (Library.Search.Objects.active w n m w.first))

Theseus.Library.Search.Objects.compare {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {i count : Nat} {δ : Library.Search.Symbols}
  (checked : Library.Search.Matches p d δ) (inputs : Library.Search.Inputs w m) (fresh : n.Fresh) (le : i ≤ w.last)
  (room : (Library.Search.Objects.localAt w n m i count).blocks.size + 2 ≤ 2 ^ 31) :
  Library.Search.Query p (Library.Search.Source.more d n Library.Search.Mode.object)
    (Library.Search.Objects.localAt w n m i count) (boolean (i != w.last))
    (Library.Method.padded (Library.Search.Objects.localAt w n m i count) 2)

Theseus.Library.Search.Objects.move {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {i count : Nat} {δ : Library.Search.Symbols}
  (checked : Library.Search.Matches p d δ) (inputs : Library.Search.Inputs w m) (fresh : n.Fresh) (lt : i < w.last)
  (room : (Library.Search.Objects.localAt w n m i count).blocks.size + 1 ≤ 2 ^ 31) :
  Library.Search.Query p (Library.Search.Source.step d n Library.Search.Mode.object)
    (Library.Search.Objects.localAt w n m i count).enter (Value.loc (Library.Search.Objects.left w n m).cursor.loc)
    (Library.Search.Objects.localAt w n m (i + 1) (count + 1)).enter

Theseus.Library.Search.Objects.engine {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {n : Library.Search.Names} {p : Program} {δ : Library.Search.Symbols} (checked : Library.Search.Matches p d δ)
  (layout : Library.Search.Layout d) (inputs : Library.Search.Inputs w m) (fresh : n.Fresh)
  (space : m.blocks.size + 4 ≤ 2 ^ 31) :
  Library.Search.Engine p w n Library.Search.Mode.object m (Library.Search.Objects.active w n m)

Theseus.Library.Search.Objects.leave {d : Library.Search.Template} {w : Library.Search.Window d}
  {n : Library.Search.Names} {m : Memory} {i count : Nat} {p : Program} {k : Code} {vs : Stack}
  (inputs : Library.Search.Inputs w m) :
  Logic.To p (State.live (Instr.leave :: k) vs (Library.Search.Objects.localAt w n m i count))
    (State.live k vs (Library.Method.padded (Library.Search.params w n m) (4 + count)))

Theseus.Library.Search.Objects.run {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {p : Program} {k : Code} {vs : Stack} {info : Info} {δ : Library.Search.Symbols} {order : List Nat} {stack : Stack}
  {xs : List Int} (checked : Library.Search.Matches p d δ) (layout : Library.Search.Layout d)
  (data : Library.Search.Suffix w m w.first xs) (hd : gather order stack = ([Value.loc w.base, Value.loc w.range], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + Library.Search.Mode.object.room xs.length ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke info (d.fn Library.Search.Mode.object) order :: k) stack m)
    (State.live k (Value.num ↑(w.first + Library.Search.seek w.key xs) :: vs)
      (Library.Method.padded m (Library.Search.Mode.object.slots w.key xs)))

Theseus.Library.Search.Selection.layout (c : Library.Search.Selection) : Library.Search.Layout c.template

Theseus.Library.Search.generic {d : Library.Search.Template} {δ : Library.Search.Symbols} {p : Program}
  (checked : Library.Search.Matches p d δ) (layout : Library.Search.Layout d) : Library.Search.Spec p d

Theseus.Library.Search.implementation {p : Program} (link : Header.Linked Library.Search.library p)
  (c : Library.Search.Selection) : Library.Search.Spec p c.template

Theseus.Library.Search.Spec.call {d : Library.Search.Template} {p : Program} {w : Library.Search.Window d} {m : Memory}
  {γ : Iris.GName} {k : Code} {vs : Stack} {i : Info} {a b : Expr} {mode : Library.Search.Mode} {xs : List Int}
  (spec : Library.Search.Spec p d) (inputs : Library.Search.Inputs w m) (length : w.first + xs.length = w.last)
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + mode.room xs.length ≤ 2 ^ 31)
  (data : Logic.Eval p a m (Value.loc w.base) m) (range : Logic.Eval p b m (Value.loc w.range) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.specialization i (d.fn mode) [a, b]) :: k) vs m) m
    (Library.Search.values γ w w.first xs) k vs
    (Logic.Indexed.retained m (mode.slots w.key xs) (Value.num ↑(Library.Search.result w xs)) []
      (Library.Search.values γ w w.first xs))

Theseus.Library.Search.Spec.framed {d : Library.Search.Template} {p : Program} {w : Library.Search.Window d}
  {m : Memory} {γ : Iris.GName} {k : Code} {vs : Stack} {i : Info} {a b : Expr} {mode : Library.Search.Mode}
  {xs left right : List Int} (spec : Library.Search.Spec p d) (inputs : Library.Search.Inputs w m)
  (start : left.length = w.first) (length : w.first + xs.length = w.last) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + mode.room xs.length ≤ 2 ^ 31) (data : Logic.Eval p a m (Value.loc w.base) m)
  (range : Logic.Eval p b m (Value.loc w.range) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.specialization i (d.fn mode) [a, b]) :: k) vs m) m
    (Library.Search.values γ w 0 (left ++ xs ++ right)) k vs
    (Logic.Indexed.retained m (mode.slots w.key xs) (Value.num ↑(Library.Search.result w xs)) []
      (Library.Search.values γ w 0 (left ++ xs ++ right)))

Theseus.Library.Search.values.suffix {d : Library.Search.Template} {w : Library.Search.Window d} {m : Memory}
  {γ : Iris.GName} {xs : List Int} (inputs : Library.Search.Inputs w m) (length : w.first + xs.length = w.last) :
  Logic.Indexed.heap γ m ∗ Library.Search.values γ w w.first xs ⊢ ⌜Library.Search.Suffix w m w.first xs⌝
```

## Pointer-pair construction of an upstream ring

```lean
Theseus.Logic.Arguments.ctor3_last {p : Program} {t : State} {w : Logic.Word} {k : Code} {vs : Stack} {m out : Memory}
  {i : Info} {x y z : Value} {a b c : Expr} {fn : String} (first : Logic.Eval p a m x m) (second : Logic.Eval p b m y m)
  (first' : Logic.Eval p a out x out) (second' : Logic.Eval p b out y out)
  (third :
    ∀ {k : Code} {vs : List Value},
      Logic.CtorSite k → Logic.Segment p (State.live (Instr.eval c :: k) vs m) (State.live k (z :: vs) out) w)
  (call :
    ∀ (order : List Nat) (stack : Stack),
      gather order stack = ([x, y, z], vs) → Logic.To p (State.live (Instr.construct i fn order :: k) stack out) t) :
  Logic.Segment p (State.live (Instr.eval (Expr.construct i fn [a, b, c]) :: k) vs m) t w

Theseus.Logic.Indexed.Range.distance {a : Addr} {m : Memory} {i j n : Nat} (range : Logic.Indexed.Range m a n)
  (left : i ≤ n) (right : j ≤ n) (fits : n < 2 ^ 63) :
  m.diff (Value.ptr (Logic.Indexed.advance a i)) (Value.ptr (Logic.Indexed.advance a j)) = Except.ok (↑i - ↑j) ∧
    -2 ^ 63 ≤ ↑i - ↑j ∧ ↑i - ↑j < 2 ^ 63

Theseus.Logic.Eval.distance {p : Program} {a : Addr} {m : Memory} {n : Nat} {l r : Expr} {info : Info}
  (range : Logic.Indexed.Range m a n) (fits : n < 2 ^ 63) (ty : info.ty = Ty.long)
  (plan :
    ∀ (k : List Instr) (vs : List Value),
      CoreLife.outgoing p (State.live (Instr.eval (Expr.binary info "-" l r) :: k) vs m) =
        [State.live (Instr.eval l :: Instr.eval r :: Instr.binary info "-" false :: k) vs m,
          State.live (Instr.eval r :: Instr.eval l :: Instr.binary info "-" true :: k) vs m])
  (left : Logic.Eval p l m (Value.ptr (Logic.Indexed.advance a n)) m) (right : Logic.Eval p r m (Value.ptr a) m) :
  Logic.Eval p (Expr.binary info "-" l r) m (Value.num ↑n) m

Theseus.Logic.Eval.address_deref {p : Program} {a : Addr} {m : Memory} {n : Nat} {l : Expr} {site loc : String}
  (range : Logic.Indexed.Range m a n) (direct : Logic.Indexed.Range.direct m a) (positive : 0 < n)
  (ptr : Logic.Eval p l m (Value.ptr a) m) :
  Logic.Eval p
    (Expr.unary { ty := Ty.int.ptr, cat := Cat.prvalue, atLoc := site } "&" false
      (Expr.unary { ty := Ty.int, cat := Cat.lvalue, atLoc := loc } "*" false l))
    m (Value.ptr a) m

Theseus.Library.Ring.Source.assert_power {p : Program} {m : Memory} : Logic.Exec p Library.Ring.Source.assertPower m m

Theseus.Library.Ring.Fresh.default_argument {f : Library.Ring.Fresh} {p : Program} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Ring.library p) (budget : f.bs.size + 10 ≤ 2 ^ 31) (tail : Logic.CtorSite k) :
  Logic.To p (State.live (Instr.eval Library.Ring.Fresh.defaultArg :: k) vs f.destination)
    (State.live k (Value.loc (f.atSlot 1) :: vs) f.tempReady)

Theseus.Library.Ring.Fresh.start {p : Program} {f : Library.Ring.Fresh} {n : Nat}
  (link : Header.Linked Library.Ring.library p) (r : Logic.Indexed.Range f.before f.base n)
  (budget : f.bs.size + 10 ≤ 2 ^ 31) :
  f.tempReady.beginRecord Library.Ring.Source.ringRecord.fields (some (Ty.record Library.Ring.ringName)) p.records none
      none false (some f.site.loc) =
    Except.ok (f.started, Value.loc f.site.loc)

Theseus.Library.Ring.Fresh.enter {p : Program} {f : Library.Ring.Fresh} {n : Nat}
  (link : Header.Linked Library.Ring.library p) (r : Logic.Indexed.Range f.before f.base n)
  (budget : f.bs.size + 10 ≤ 2 ^ 31) (k : Code) (vs : Stack) :
  enterFunction p Library.Ring.ctorName (Value.ptr f.site.loc :: f.ctorArgs n) k vs f.started =
    Except.ok
      (State.live
        (Instr.exec Library.Ring.Source.ctorBody :: Instr.endCall Library.Ring.ctorName Ty.void :: Instr.barrier :: k)
        vs (f.stage n 0))

Theseus.Library.Ring.Fresh.launch {p : Program} {f : Library.Ring.Fresh} {n : Nat}
  (link : Header.Linked Library.Ring.library p) (r : Logic.Indexed.Range f.before f.base n)
  (budget : f.bs.size + 10 ≤ 2 ^ 31) {i : Info} (type : i.ty = Ty.record Library.Ring.ringName) (k : Code) (vs : Stack)
  (order : List Nat) (args : Stack) (hd : gather order args = (f.ctorArgs n, vs)) :
  launchCtor p i Library.Ring.ctorName order (Instr.initLocal i f.binding f.site.loc :: k) args f.tempReady false =
    State.live (Instr.exec Library.Ring.Source.ctorBody :: f.continuation i k) vs (f.stage n 0)

Theseus.Library.Ring.Fresh.init_body {p : Program} {f : Library.Ring.Fresh} {n : Nat} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Ring.library p) (r : Logic.Indexed.Range f.before f.base n)
  (direct : Logic.Indexed.Range.direct f.before f.base) (pos : 0 < n) (bound : n ≤ 2 ^ 32) :
  Logic.Segment p (State.live (Instr.exec Library.Ring.Source.ctorBody :: k) vs (f.stage n 0))
    (State.live k vs (f.stage n 5)) f.events

Theseus.Library.Ring.Fresh.constructed (f : Library.Ring.Fresh) (n : Nat) : f.Constructed (f.after n)

Theseus.Library.Ring.Fresh.publish (f : Library.Ring.Fresh) (n : Nat) :
  (f.completed n).onExit "" (Value.loc f.site.loc) = f.current n f.published f.sc

Theseus.Library.Ring.Fresh.expire (f : Library.Ring.Fresh) (n : Nat) : (f.cleanup n none).leave = f.after n

Theseus.Library.Ring.Fresh.transfer {f : Library.Ring.Fresh} {n : Nat} {p : Program} {k : Code} {vs : Stack} {i : Info}
  (r : Logic.Indexed.Range f.before f.base n) :
  Logic.To p (State.live (f.tail i k) vs (f.current n f.published f.sc)) (State.live k vs (f.after n))

Theseus.Library.Ring.Fresh.exec {f : Library.Ring.Fresh} {n : Nat} {p : Program} {k : Code} {vs : Stack} {i : Info}
  {left right : Expr} (link : Header.Linked Library.Ring.library p) (type : i.ty = Ty.record Library.Ring.ringName)
  (args : f.Arguments p n left right) (r : Logic.Indexed.Range f.before f.base n)
  (direct : Logic.Indexed.Range.direct f.before f.base) (pos : 0 < n) (bound : n ≤ 2 ^ 32)
  (budget : f.bs.size + 10 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.exec (f.stmt i left right) :: k) vs f.before) (State.live k vs (f.after n))
    f.events
```

## Side effects, fresh storage and in-capacity insertion

```lean
Theseus.Logic.Indexed.finish_assign {p : Program} {out : Memory} {a : Addr} {b : Block} {t : Ty} {i : Info} {g : Nat}
  {v w : Value} {l : Expr} {k : Code} {vs : Stack} (lhs : Logic.Eval p l out (Value.loc a) out)
  (slot : Logic.Indexed.Slot out a b g t Phase.live w) :
  Logic.To p (State.live (Instr.eval l :: Instr.binary i "=" true :: k) (v :: vs) out)
    (State.live k (Value.loc a :: vs) (Logic.Indexed.put out a b v))

Theseus.Logic.Indexed.assign_after {p : Program} {m out : Memory} {a : Addr} {b : Block} {t : Ty} {i : Info} {g : Nat}
  {v w : Value} {l r : Expr} (rhs : Logic.Eval p r m v out) (lhs : Logic.Eval p l out (Value.loc a) out)
  (slot : Logic.Indexed.Slot out a b g t Phase.live w) :
  Logic.Eval p (Expr.binary i "=" l r) m (Value.loc a) (Logic.Indexed.put out a b v)

Theseus.Library.Method.Returning.close {m out : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg}
  (h : Library.Method.Returning m out cls a arg) :
  out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = Library.Method.restored m out

Theseus.Library.Method.Returning.normal {m out : Memory} {cls fn : String} {a : Addr} {arg : Library.Method.Arg}
  {p : Program} {k : Code} {vs : Stack} (h : Library.Method.Returning m out cls a arg) (notMain : fn ≠ "main") :
  Logic.To p (State.live (Instr.leave :: Instr.endCall fn Ty.void :: k) vs out)
    (State.live k (Value.unit :: vs) (Library.Method.restored m out))

Theseus.Library.Method.Returning.unwind {m out : Memory} {cls fn : String} {a : Addr} {arg : Library.Method.Arg}
  {p : Program} {k : Code} {vs : Stack} {ex : ExceptionObject} {rest : Code}
  (h : Library.Method.Returning m out cls a arg)
  (next : nextUnwind ex rest = UnwindTarget.cleanup [Instr.leave] (Instr.endCall fn Ty.void :: k)) :
  Logic.To p (State.live (Instr.propagate ex :: rest) vs out)
    (State.live (Instr.propagate ex :: k) vs (Library.Method.restored m out))

Theseus.Library.Method.Returning.install {m out : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg}
  (h : Library.Method.Returning m out cls a arg) (b : Block) :
  Library.Method.Returning m (Library.Dynamic.install out b) cls a arg ∧
    Library.Method.restored m (Library.Dynamic.install out b) =
      Library.Dynamic.install (Library.Method.restored m out) b

Theseus.Library.Method.Returning.changed {m out : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg}
  {W : Nat → Prop} {d : Nat} (c : Logic.Indexed.Changes (Library.Method.body cls a arg m) out d W) (cost : arg.cost = 1)
  (outside : ¬W m.blocks.size) :
  Library.Method.Returning m out cls a arg ∧ Logic.Indexed.Changes m (Library.Method.restored m out) (d + 1) W

Theseus.Library.Added.changes {m out : Memory} {d : Nat} {W A : Nat → Prop} (h : Logic.Indexed.Changes m out d W) :
  Library.Added m out d W A

Theseus.Library.Added.trans {m out mid : Memory} {d e : Nat} {W V A B L : Nat → Prop} (h : Library.Added m mid d W A)
  (next : Library.Added mid out e V B) (write : ∀ (j : Nat), j < m.blocks.size → V j → W j)
  (keep : ∀ (j : Nat), A j → L j) (add : ∀ (j : Nat), B j → L j) : Library.Added m out (d + e) W L

Theseus.Library.Added.after {m out mid : Memory} {d e : Nat} {W V A : Nat → Prop} (h : Library.Added m mid d W A)
  (next : Logic.Indexed.Changes mid out e V) (write : ∀ (j : Nat), V j → W j) : Library.Added m out (d + e) W A

Theseus.Library.Added.restore {m out : Memory} {d : Nat} {W A : Nat → Prop} {cls : String} {a : Addr}
  {arg : Library.Method.Arg} (h : Library.Added (Library.Method.body cls a arg m) out d W A) (one : arg.cost = 1)
  (outside : ¬W m.blocks.size) :
  Library.Method.Returning m out cls a arg ∧ Library.Added m (Library.Method.restored m out) (d + 1) W A

Theseus.Library.Mini.State.Borrow.push {q : Library.Mini.State} {i : Nat} {y : Library.Mini.Item} (view : q.Borrow i y)
  (x : Library.Mini.Item) : (q.push x).Borrow i y

Theseus.Library.Mini.State.Legal.push {q : Library.Mini.State} {x : Library.Mini.Item} (h : q.Legal)
  (space : q.size < q.cap) (fits : Logic.Fits x.value) (fresh : ∀ (j : Nat), x.owns j → ¬q.dynamic j) : (q.push x).Legal

Theseus.Library.Mini.Tracked.Build.add (f : Library.Mini.Tracked.Build) (W : Nat → Prop) :
  Library.Added (f.m none) f.allocated 5 W f.x.owns

Theseus.Library.Mini.Ready.replan {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanLayout out q.plan)
  (keep : ∀ (j : Nat), q.owns s j → Library.Mini.Kept m out j) : Library.Mini.Ready out s q

Theseus.Library.Mini.Source.append_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.appendName) p.funcs = some Library.Mini.Source.append

Theseus.Library.Mini.Append.check {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m)
    (State.live
      (Instr.invoke (Library.Mini.Source.info "58:5" Ty.void) Library.Mini.allocationName [0] ::
        Library.Mini.Append.tail k)
      (Value.ptr q.plan.loc :: vs) (Library.Mini.Append.localAt m s src))

Theseus.Library.Mini.Append.paid {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {src : Library.Mini.Item}
  {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt m q.plan b) :
  Library.Mini.PlanAt (Library.Mini.Append.charged m s q src b) q.plan (b.spend Library.Mini.Charge.allocation) ∧
    Logic.Indexed.Changes (Library.Mini.Append.localAt m s src) (Library.Mini.Append.charged m s q src b) 1 q.plan.owns

Theseus.Library.Mini.Append.charge {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m)
    (State.live (Library.Mini.Append.writes k) vs (Library.Mini.Append.charged m s q src b))

Theseus.Library.Mini.Append.read {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {src : Library.Mini.Item}
  {b : Library.Mini.Budget} {p : Program} (plan : Library.Mini.PlanAt m q.plan b) :
  Logic.Eval p Library.Mini.Source.appendArg (Library.Mini.Append.charged m s q src b).enter (Value.loc src.loc)
    (Library.Mini.Append.charged m s q src b).enter

Theseus.Library.Mini.Append.retained {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt m q.plan b)
  (borrow : Library.Mini.Tracked.Members m q.plan src) (apart : ∀ (j : Nat), src.owns j → ¬q.plan.owns j) :
  Library.Mini.Tracked.Members (Library.Mini.Append.charged m s q src b) q.plan src

Theseus.Library.Mini.Append.abort {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {vs : Stack} {k : Code} {d : Nat} {rest : Code}
  {start : State} {code : Int} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt out q.plan b)
  (c : Logic.Indexed.Changes (Library.Mini.Append.localAt m s src) out d q.plan.owns)
  (next :
    nextUnwind (Library.Catch.object out.blocks.size) rest =
      UnwindTarget.cleanup [Instr.leave] (Instr.endCall Library.Mini.appendName Ty.void :: k))
  (run :
    Logic.To p start
      (State.live (Instr.propagate (Library.Catch.object out.blocks.size) :: rest) vs
        (Library.Dynamic.install out (Library.Dynamic.Rollback.errorBlock code)))) :
  Library.Mini.Append.unwind p start m s q b (d + 1) code k vs

Theseus.Library.Mini.Append.denied {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (zero : b.allocations = 0) (room : m.blocks.size + 3 ≤ 2 ^ 31)
  (safe : escapesCleanup (Library.Catch.object (m.blocks.size + 2)) k = false) :
  Library.Mini.Append.unwind p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m) m s q b 2 71 k
    vs

Theseus.Library.Mini.Append.failed {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (apart : ∀ (j : Nat), src.owns j → ¬q.plan.owns j)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (zero : b.copies = 0) (room : m.blocks.size + 8 ≤ 2 ^ 31)
  (safe : escapesCleanup (Library.Catch.object (m.blocks.size + 7)) k = false) :
  Library.Mini.Append.unwind p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m) m s q
    (b.spend Library.Mini.Charge.allocation) 7 72 k vs

Theseus.Library.Mini.Append.copied {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (apart : ∀ (j : Nat), src.owns j → ¬q.plan.owns j)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0) (room : m.blocks.size + 7 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m)
    (State.live (Library.Mini.Append.assign k) (Value.ptr (Library.Mini.Append.make m s q src b).x.loc :: vs)
      (Library.Mini.Append.result m s q src b).enter)

Theseus.Library.Mini.Append.vector {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  (v : Library.Mini.VectorAt m s q) : Library.Mini.VectorAt (Library.Mini.Append.increase m s q x) s (q.push x)

Theseus.Library.Mini.Append.increment {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {p : Program} (v : Library.Mini.VectorAt m s q) (ctx : Library.Mini.Context m s q)
  (legal : (q.push x).Legal) : Logic.Exec p Library.Mini.Source.appendInc m (Library.Mini.Append.increase m s q x)

Theseus.Library.Mini.Append.write {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {p : Program} {t : Block} {k : Code} {vs : Stack} (v : Library.Mini.VectorAt m s q) (ctx : Library.Mini.Context m s q)
  (tab : Library.Mini.LiveTable m q.table t q.items q.cap) (space : q.size < q.cap) :
  Logic.To p (State.live (Library.Mini.Append.assign k) (Value.ptr x.loc :: vs) m.enter)
    (State.live (Instr.exec Library.Mini.Source.appendInc :: Library.Mini.Append.exit k) vs
      (Library.Mini.Append.bind m q t x))

Theseus.Library.Mini.Append.publish {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {t : Block} {k : Code} {vs : Stack}
  (h : Library.Mini.Ready m s q) (ctx : Library.Mini.Context m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (item : Library.Mini.ItemAt m q.plan x) (fresh : ∀ (j : Nat), x.owns j → ¬q.touches s j) (space : q.size < q.cap)
  (fits : Logic.Fits x.value) (tab : Library.Mini.LiveTable m q.table t q.items q.cap) :
  ∃ out,
    Logic.To p (State.live (Library.Mini.Append.assign k) (Value.ptr x.loc :: vs) m.enter)
        (State.live (Library.Mini.Append.exit k) vs out) ∧
      Logic.Indexed.Changes m out 0 (Library.Mini.Append.targets s q) ∧
        Library.Mini.Ready out s (q.push x) ∧ Library.Mini.PlanAt out q.plan b

Theseus.Library.Mini.Append.identity {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt m q.plan b) :
  (Library.Mini.Append.make m s q src b).x = Library.Mini.Append.nextItem m src

Theseus.Library.Mini.Append.before_write {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt m q.plan b) :
  have out := Library.Mini.Append.result m s q src b;
  Library.Added (Library.Mini.Append.localAt m s src) out 6 q.plan.owns (Library.Mini.Append.nextItem m src).owns ∧
    Library.Mini.PlanAt out q.plan (Library.Mini.Append.nextBudget b) ∧
      Library.Mini.ItemAt out q.plan (Library.Mini.Append.nextItem m src)

Theseus.Library.Mini.Append.fresh {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} (h : Library.Mini.Ready m s q) (j : Nat)
  (own : (Library.Mini.Append.nextItem m src).owns j) : ¬q.touches s j

Theseus.Library.Mini.Append.success {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {vs stack : Stack}
  {k : Code} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan src)
  (apart : ∀ (j : Nat), src.owns j → ¬q.plan.owns j)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc src.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0) (space : q.size < q.cap)
  (fits : Logic.Fits src.value) (room : m.blocks.size + 7 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.invoke i Library.Mini.appendName order :: k) stack m)
        (State.live k (Value.unit :: vs) out) ∧
      Library.Added m out 7 (q.touches s) (Library.Mini.Append.nextItem m src).owns ∧
        Library.Mini.Ready out s (q.push (Library.Mini.Append.nextItem m src)) ∧
          Library.Mini.PlanAt out q.plan (Library.Mini.Append.nextBudget b)

Theseus.Library.Mini.Append.Spec.call {q : Library.Mini.State} {p : Program} {v : Library.Mini.View}
  {pv : Library.Mini.PlanView} {borrow : Library.Mini.Append.SourceView} {γ : Iris.GName} {m : Memory}
  {s : Library.Mini.Site} {b : Library.Mini.Budget} {src : Library.Mini.Item} {k : Code} {vs : Stack} {i : Info}
  {self arg : Expr} (spec : Library.Mini.Append.Spec p v pv borrow) (live : v.live s q m) (plan : pv.live q.plan m)
  (input : Library.Mini.Append.Input borrow m s q src) (space : q.size < q.cap) (budget : b.Legal)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 8 ≤ 2 ^ 31)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (source : Logic.Eval p arg m (Value.loc src.loc) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i Library.Mini.appendName [self, arg]) :: k) vs m) m
    (Library.Mini.usingPlan v pv γ s q b) k vs (Library.Mini.Append.post v pv γ m s q src b)

Theseus.Library.Mini.Append.read_source {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {src : Library.Mini.Item} (h : Library.Mini.Ready m s q)
  (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q src) :
  Library.Mini.Tracked.Members m q.plan src ∧ Logic.Fits src.value ∧ ∀ (j : Nat), src.owns j → ¬q.plan.owns j

Theseus.Library.Mini.Append.rollback {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b c : Library.Mini.Budget} {p : Program} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName} {d : Nat}
  {code : Int} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (failed : Library.Mini.Append.unwind p start m s q c d code k vs) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Append.fault Library.Mini.concrete Library.Mini.concretePlan γ m s q c d code)

Theseus.Library.Mini.Append.implementation {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Append.Spec p Library.Mini.concrete Library.Mini.concretePlan Library.Mini.Tracked.Members
```

## Destruction and allocation refusal during growth

```lean
Theseus.Library.ScalarFields.actions {m : Memory} {root : Nat} {xs : List Library.ScalarFields.Field}
  (live : ∀ (f : Library.ScalarFields.Field), f ∈ xs → f.Live m root) :
  m.fieldActions (List.map Library.ScalarFields.Field.desc xs) = List.map Library.ScalarFields.Field.action xs.reverse

Theseus.Library.ScalarFields.run {m : Memory} {root : Nat} {p : Program} {k : Code} {vs : Stack}
  {xs : List Library.ScalarFields.Field} (live : ∀ (f : Library.ScalarFields.Field), f ∈ xs → f.Live m root)
  (unique : (Library.ScalarFields.locations xs).Nodup) :
  ∃ out,
    Logic.To p (State.live (List.map Library.ScalarFields.Field.destroy xs ++ k) vs m) (State.live k vs out) ∧
      Library.ScalarFields.Ended m out root xs

Theseus.Library.ScalarFields.teardown {m : Memory} {root : Nat} {b : Block} {p : Program} {k : Code} {vs : Stack}
  {xs : List Library.ScalarFields.Field} (shape : Library.ScalarFields.Shape b xs)
  (header : m.blocks[root]? = some (some b)) (nz : root ≠ 0)
  (unique : (root :: Library.ScalarFields.locations xs).Nodup)
  (live : ∀ (f : Library.ScalarFields.Field), f ∈ xs → f.Live m root) (runtime : m.constantFloor = none) :
  ∃ out,
    Logic.To p (State.live (Instr.destroyMembers (Value.loc { block := root }) :: k) vs m) (State.live k vs out) ∧
      Library.Reclaim m out 0 (fun x => x ∈ root :: Library.ScalarFields.locations xs) fun x =>
        x ∈ root :: Library.ScalarFields.locations xs

Theseus.Library.Method.Direct.begin_implicit {m : Memory} {b : Block} {a : Addr} {cls : String} {p : Program} {k : Code}
  {vs : Stack} (h : Library.Method.Direct m a b cls) (zero : a.index = 0) (live : b.phase = Phase.live)
  (owed : b.owedAt = none) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc a) :: k) vs m)
    (State.live (Instr.destroyMembers (Value.loc a) :: k) vs (Library.Method.Direct.during m a b))

Theseus.Library.Mini.VectorLayout.teardown {s : Library.Mini.Site} {m : Memory} {p : Program} {k : Code} {vs : Stack}
  {phase : Phase} (h : Library.Mini.VectorLayout m s phase) :
  ∃ out,
    Logic.To p (State.live (Instr.destroyMembers (Value.loc s.loc) :: k) vs m) (State.live k vs out) ∧
      Library.Reclaim m out 0 s.owns s.owns

Theseus.Library.Mini.PlanLayout.destroy {r : Library.Mini.Plan} {m : Memory} {p : Program} {k : Code} {vs : Stack}
  (h : Library.Mini.PlanLayout m r) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc r.loc) :: k) vs m) (State.live k vs out) ∧
      Library.Reclaim m out 0 r.owns r.owns

Theseus.Library.Mini.Backing.dropTable {p : Program} {m : Memory} {j cap : Nat} (h : Library.Mini.Backing m j [] cap)
  (rt : m.constantFloor = none) (pos arg : String)
  (ptr : Logic.Eval p (Library.Mini.Source.load arg Library.Mini.Source.data) m (Value.ptr { block := j }) m) :
  ∃ out,
    Logic.Exec p (Stmt.eval (Library.Mini.Source.freeSlots pos arg)) m out ∧
      Library.Reclaim m out 0 (fun i => cap ≠ 0 ∧ j = i) fun i => cap ≠ 0 ∧ j = i

Theseus.Library.Mini.discard {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {phase : Phase} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q phase) (ctx : Library.Mini.Context m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : phase = Phase.live ∨ phase = Phase.destroying) (dispatch : Library.Mini.Dispatch s phase k)
  (room : m.blocks.size + 2 * q.size + 1 ≤ 2 ^ 31) (callPos freePos arg : String) :
  ∃ out,
    Logic.Segment p (State.live (List.map Instr.exec (Library.Mini.Source.discard callPos freePos arg) ++ k) vs m)
        (State.live k vs out) (Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size + 1) (q.touches s) q.dynamic ∧
        Library.Mini.VectorAt out s q.cleared phase ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Destruction.active {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b) :
  Library.Mini.Ready (Library.Mini.Destruction.during m s) s q Phase.destroying ∧
    Library.Mini.PlanAt (Library.Mini.Destruction.during m s) q.plan b

Theseus.Library.Mini.Destruction.body {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q Phase.destroying) (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (room : m.blocks.size + 2 * q.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p
        (State.live (List.map Instr.exec Library.Mini.Source.destroyBody ++ Library.Mini.Destruction.rest s k) vs
          (Library.Mini.localMem s Library.Method.Arg.none m))
        (State.live k vs out) (Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size + 2) (q.touches s) (q.owns s) ∧
        Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.destroy {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (room : m.blocks.size + 2 * q.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.destroy Library.Mini.dtorName (Value.loc s.loc) :: k) vs m) (State.live k vs out)
        (s.entry :: Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size + 2) (q.touches s) (q.owns s) ∧
        Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Site.entries_once (s : Library.Mini.Site) {xs : List Library.Mini.Item}
  (ok : Library.Mini.separated xs) : (s.entry :: Library.Mini.releases xs).Nodup

Theseus.Library.Mini.Ready.destroy_exact {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {cost : Nat} (before : Library.Mini.Ready m s q) (after : Library.Mini.PlanAt out q.plan b)
  (step : Library.Reclaim m out cost (q.touches s) (q.owns s)) : Library.Mini.Expired m out (q.owns s)

Theseus.Library.Mini.Destructor.use {p : Program} {v : Library.Mini.View} {pv : Library.Mini.PlanView} {γ : Iris.GName}
  {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  {R : Logic.Assertion} {w : Logic.Word} {Φ : Logic.Post} (spec : Library.Mini.Destructor p v pv) (live : v.live s q m)
  (plan : pv.live q.plan m) (legal : b.Legal) (room : m.blocks.size + 2 * q.size + 2 ≤ 2 ^ 31)
  (continueWith :
    ∀ (out : Memory),
      pv.live q.plan out →
        Library.Reclaim m out (2 * q.size + 2) (q.touches s) (q.owns s) →
          Library.Mini.Expired m out (q.owns s) →
            (s.entry :: Library.Mini.releases q.items).Nodup →
              Logic.Indexed.heap γ out ∗ pv.own γ q.plan (Library.Mini.counted b q.items) ∗ R ⊢
                Logic.wp p (State.live k vs out) (w ++ s.entry :: Library.Mini.releases q.items) Φ) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan v pv γ s q b ∗ R ⊢
    Logic.wp p (State.live (Instr.destroy Library.Mini.dtorName (Value.loc s.loc) :: k) vs m) w Φ

Theseus.Library.Mini.PlanDestructor.use {p : Program} {pv : Library.Mini.PlanView} {γ : Iris.GName} {m : Memory}
  {r : Library.Mini.Plan} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {R : Logic.Assertion} {w : Logic.Word}
  {Φ : Logic.Post} (spec : Library.Mini.PlanDestructor p pv) (live : pv.live r m)
  (continueWith :
    ∀ (out : Memory),
      Library.Reclaim m out 0 r.owns r.owns →
        Library.Mini.Expired m out r.owns → Logic.Indexed.heap γ out ∗ R ⊢ Logic.wp p (State.live k vs out) w Φ) :
  Logic.Indexed.heap γ m ∗ pv.own γ r b ∗ R ⊢ Logic.wp p (State.live (Instr.destroy "" (Value.loc r.loc) :: k) vs m) w Φ

Theseus.Library.Mini.destructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Destructor p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.planDestructor (p : Program) : Library.Mini.PlanDestructor p Library.Mini.concretePlan

Theseus.Library.Mini.Growth.entry {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Library.Mini.Budget} (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt g.f.before g.r b)
  (room : g.f.bs.size + 7 ≤ 2 ^ 31) :
  enterFunction p Library.Mini.tableCtorName [Value.ptr g.f.site.loc, Value.loc g.r.loc, Value.num ↑g.cap]
      (Instr.drop :: g.f.next i k) vs g.f.started =
    Except.ok (State.live (Instr.exec Library.Mini.Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0))

Theseus.Library.Mini.Growth.launch {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Library.Mini.Budget} {ref bound : Expr} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 7 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before)
    (State.live (Instr.exec Library.Mini.Source.tableCtor.body :: g.endCtor i k) vs (g.frame 0))

Theseus.Library.Mini.Growth.fields {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack}
  {b : Library.Mini.Budget} (plan : Library.Mini.PlanAt g.f.before g.r b) :
  Logic.To p (State.live (Instr.exec Library.Mini.Source.tableCtor.body :: k) vs (g.frame 0))
    (State.live (List.map Instr.exec Library.Mini.Source.tableBody ++ Instr.leave :: k) vs g.inside)

Theseus.Library.Mini.Growth.active {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (plan : Library.Mini.PlanAt g.f.before g.r b) : Library.Mini.VectorAt g.inside g.f.site g.initial Phase.constructing

Theseus.Library.Mini.Growth.check {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Library.Mini.Budget} {ref bound : Expr} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 7 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before)
    (State.live (Instr.invoke (Library.Mini.Source.info "53:5" Ty.void) Library.Mini.allocationName [0] :: g.tail i k)
      (Value.ptr g.r.loc :: vs) g.inside)

Theseus.Library.Mini.Growth.charge {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Library.Mini.Budget} {ref bound : Expr} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before)
    (State.live (Instr.exec Library.Mini.Growth.assign :: Instr.leave :: g.endCtor i k) vs (g.charged b))

Theseus.Library.Mini.Growth.raise {p : Program} {g : Library.Mini.Growth} {k : Code} {vs : Stack} {i : Info}
  {b : Library.Mini.Budget} {ref bound : Expr} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) (ordinary : Logic.Object.Ordinary k)
  (zero : b.allocations = 0) (safe : escapesCleanup g.ex k = false) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before)
    (State.live (Instr.propagate g.ex :: g.tail i k) vs g.aborted)

Theseus.Library.Mini.Growth.Returning.leave {g : Library.Mini.Growth} {m : Memory} (h : g.Returning m) :
  m.actions = [] ∧ m.leave.actions = [] ∧ m.leave.leave = g.close m

Theseus.Library.Mini.Growth.Returning.unwind {g : Library.Mini.Growth} {m : Memory} {k : Code} {vs : Stack}
  {p : Program} {i : Info} (h : g.Returning m) :
  Logic.To p (State.live (Instr.propagate g.ex :: g.tail i k) vs m)
    (State.live
      (Instr.destroyMembers (Value.loc g.f.site.loc) ::
        Instr.propagate g.ex :: Instr.initLocal i g.f.binding g.f.site.loc :: k)
      vs (g.close m))

Theseus.Library.Mini.Growth.abandon {g : Library.Mini.Growth} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  {p : Program} (plan : Library.Mini.PlanAt g.f.before g.r b) :
  Logic.To p (State.live (Instr.destroyMembers (Value.loc g.f.site.loc) :: k) vs (g.close g.aborted))
    (State.live k vs g.retired)

Theseus.Library.Mini.Growth.failure {g : Library.Mini.Growth} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  {p : Program} {i : Info} {ref bound : Expr} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) (ordinary : Logic.Object.Ordinary k)
  (zero : b.allocations = 0) (safe : escapesCleanup g.ex k = false) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before)
    (State.live (Instr.propagate g.ex :: Instr.initLocal i g.f.binding g.f.site.loc :: k) vs g.retired)

Theseus.Library.Mini.Growth.failed_plan {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (plan : Library.Mini.PlanAt g.f.before g.r b) : Library.Mini.PlanAt g.retired g.r b

Theseus.Library.Mini.Growth.failed_scope {g : Library.Mini.Growth} {k rest : Code} {vs : Stack} {p : Program} {i : Info}
  (empty : g.f.sc = { }) (next : nextUnwind g.ex k = UnwindTarget.cleanup [Instr.leave] rest) :
  Logic.To p (State.live (Instr.propagate g.ex :: Instr.initLocal i g.f.binding g.f.site.loc :: k) vs g.retired)
    (State.live (Instr.propagate g.ex :: rest) vs g.exception)
```

## Borrowing, upstream destruction and literal calls

```lean
Theseus.Library.Ring.Held.preserve {f : Library.Ring.Fresh} {m out : Memory} (h : Library.Ring.Held f m)
  (keep :
    ∀ (j : Nat) (b : Block),
      f.owns j →
        m.blocks[j]? = some (some b) →
          ∃ cells,
            out.blocks[j]? =
              some
                (some
                  { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt,
                    generation := b.generation, ty := b.ty, size := b.size, fill := b.fill, cells := cells,
                    scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
                    destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements,
                    pending := b.pending, arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole,
                    derivedRoot := b.derivedRoot, zeroed := b.zeroed })) :
  Library.Ring.Held f out

Theseus.Library.Ring.Fresh.held {f : Library.Ring.Fresh} {n : Nat} (r : Logic.Indexed.Range f.before f.base n) :
  Library.Ring.Held f (f.after n)

Theseus.Library.Ring.Fresh.after_range {f : Library.Ring.Fresh} {n : Nat} (r : Logic.Indexed.Range f.before f.base n) :
  Logic.Indexed.Range (f.after n) f.base n

Theseus.Library.Ring.Fresh.live {f : Library.Ring.Fresh} {n : Nat} (r : Logic.Indexed.Range f.before f.base n)
  (pos : 0 < n) (limit : n ≤ 2 ^ 32) : Library.Ring.Live f.site n (f.after n)

Theseus.Library.Ring.privateTickets.own {f : Library.Ring.Fresh} {q : Library.Circular.Buffer Int} {γ : Iris.GName} :
  Logic.tickets γ (Library.Ring.privateTickets f q) ⊣⊢ Library.Ring.fields f.site γ q ∗ Library.Ring.storage f.site γ

Theseus.Library.Ring.privateTickets.complete {f : Library.Ring.Fresh} {q : Library.Circular.Buffer Int} {m : Memory}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Ring.Held f m) (ok : Logic.Indexed.Valid m k e)
  (inside : f.owns k.fst) : k ∈ List.map Prod.fst (Library.Ring.privateTickets f q)

Theseus.Library.Ring.privateTickets.issue {f : Library.Ring.Fresh} {γ : Iris.GName} {n : Nat} {cells : List Int}
  (r : Logic.Indexed.Range f.before f.base n) :
  Logic.Indexed.heap γ f.before ⊢
    |==>
      (Logic.Indexed.heap γ (f.after n) ∗
        Library.Ring.fields f.site γ (Library.Circular.Buffer.borrow cells n) ∗ Library.Ring.storage f.site γ)

Theseus.Library.Ring.privateTickets.retire {f : Library.Ring.Fresh} {q : Library.Circular.Buffer Int} {γ : Iris.GName}
  {m out : Memory} (h : Library.Ring.Held f m) (d : Library.Ring.Destroyed f m out)
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.Ring.fields f.site γ q ∗ Library.Ring.storage f.site γ ⊢
    |==> Logic.Indexed.heap γ out

Theseus.Library.Ring.construct_spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Construct p Library.Ring.concrete Library.Ring.attached

Theseus.Library.Ring.return_borrow {f : Library.Ring.Fresh} {n : Nat} {m out : Memory} {γ : Iris.GName} {xs : List Int}
  (h : Library.Ring.Held f m) (live : Library.Ring.Live f.site n m) (d : Library.Ring.Destroyed f m out) :
  Logic.Indexed.heap γ m ∗ Library.Ring.representation f.site n γ xs ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        ∃ cells,
          ⌜Library.Ring.Physical n cells xs ∧ Logic.Indexed.Range out f.base n⌝ ∗
            Logic.Indexed.slice γ f.base f.gen cells)

Theseus.Library.Ring.Cleanup.start {p : Program} {k : Code} {vs : Stack} {m : Memory} {f : Library.Ring.Fresh}
  (h : Library.Ring.Held f m) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc f.site.loc) :: k) vs m)
        (State.live (Instr.destroyMembers (Value.loc f.site.loc) :: k) vs out) ∧
      Library.Ring.Cleanup.During m f out 5

Theseus.Library.Ring.Cleanup.order {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {f : Library.Ring.Fresh}
  (d : Library.Ring.Cleanup.During m f cur 5) :
  Logic.To p (State.live (Instr.destroyMembers (Value.loc f.site.loc) :: k) vs cur)
    (State.live
      (Instr.destroy "" (Value.loc f.site.popper) ::
        Library.Ring.Cleanup.action f Library.Ring.Field.front ::
          Library.Ring.Cleanup.action f Library.Ring.Field.limit ::
            Library.Ring.Cleanup.action f Library.Ring.Field.used ::
              Library.Ring.Cleanup.action f Library.Ring.Field.data :: Instr.endObject (Value.loc f.site.loc) :: k)
      vs cur)

Theseus.Library.Ring.Cleanup.popper {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {f : Library.Ring.Fresh}
  (d : Library.Ring.Cleanup.During m f cur 5) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc f.site.popper) :: k) vs cur) (State.live k vs out) ∧
      Library.Ring.Cleanup.During m f out 4

Theseus.Library.Ring.Cleanup.scalar {p : Program} {k : Code} {vs : Stack} {m cur : Memory} {f : Library.Ring.Fresh}
  (u : Library.Ring.Field) (d : Library.Ring.Cleanup.During m f cur u.number) :
  ∃ out,
    Logic.To p (State.live (Library.Ring.Cleanup.action f u :: k) vs cur) (State.live k vs out) ∧
      Library.Ring.Cleanup.During m f out (u.number - 1)

Theseus.Library.Ring.Cleanup.members_done {p : Program} {k : Code} {vs : Stack} {m : Memory} {f : Library.Ring.Fresh}
  (h : Library.Ring.Held f m) :
  ∃ cur,
    Logic.To p (State.live (Instr.destroy "" (Value.loc f.site.loc) :: k) vs m)
        (State.live (Instr.endObject (Value.loc f.site.loc) :: k) vs cur) ∧
      Library.Ring.Cleanup.During m f cur 0

Theseus.Library.Ring.Cleanup.release {m cur : Memory} {f : Library.Ring.Fresh} (h : Library.Ring.Held f m)
  (d : Library.Ring.Cleanup.During m f cur 0) :
  cur.finishDestruction (Value.loc f.site.loc) =
    { blocks := Library.Ring.Cleanup.cleared cur.blocks f.bs.size, scopes := cur.scopes }

Theseus.Library.Ring.Cleanup.destroy {p : Program} {k : Code} {vs : Stack} {m : Memory} {f : Library.Ring.Fresh}
  (h : Library.Ring.Held f m) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc f.site.loc) :: k) vs m) (State.live k vs out) ∧
      Library.Ring.Destroyed f m out

Theseus.Library.Ring.destroy_spec {p : Program} : Library.Ring.Destroy p Library.Ring.concrete Library.Ring.attached

Theseus.Library.Ring.spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Spec p Library.Ring.concrete Library.Ring.attached

Theseus.Library.Ring.recover : Library.Ring.Recover Library.Ring.concrete Library.Ring.attached

Theseus.Library.ScalarTemporary.eval {p : Program} {m : Memory} {z : Int} (pos : String) (fit : Logic.Fits z)
  (room : m.blocks.size < 2 ^ 31) :
  Logic.Eval p (Library.ScalarTemporary.expr pos z) m.enter (Value.loc (Library.ScalarTemporary.addr m))
    (Library.ScalarTemporary.active m z)

Theseus.Library.ScalarTemporary.issue {m : Memory} {γ : Iris.GName} (z : Int) (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ (Library.ScalarTemporary.active m z) ∗
        Logic.Indexed.owner γ m.blocks.size Storage.auto Ty.int 1 ∗
          Logic.Indexed.integer γ (Library.ScalarTemporary.addr m) 0 z)

Theseus.Library.ScalarTemporary.leave {p : Program} {m out : Memory} {z : Int} {k : Code} {vs : Stack} {cost : Nat}
  {W : Nat → Prop} (step : Logic.Indexed.Changes (Library.ScalarTemporary.active m z) out cost W) :
  Logic.To p (State.live (Instr.leave :: k) vs out) (State.live k vs (Library.ScalarTemporary.clear m out))

Theseus.Library.ScalarTemporary.retire {m out : Memory} {z : Int} {γ : Iris.GName} {cost : Nat} {W : Nat → Prop}
  (step : Logic.Indexed.Changes (Library.ScalarTemporary.active m z) out cost W) (nz : m.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ out ∗
      Logic.Indexed.owner γ m.blocks.size Storage.auto Ty.int 1 ∗
        Logic.Indexed.integer γ (Library.ScalarTemporary.addr m) 0 z ⊢
    |==> Logic.Indexed.heap γ (Library.ScalarTemporary.clear m out)

Theseus.Library.ScalarTemporary.changed {m out : Memory} {z : Int} {cost : Nat} {W : Nat → Prop}
  (step : Logic.Indexed.Changes (Library.ScalarTemporary.active m z) out cost W) :
  Logic.Indexed.Changes m (Library.ScalarTemporary.clear m out) (1 + cost) W

Theseus.Library.Ring.Client.entryWindow :
  Library.Ring.Client.Entry Library.Ring.window Library.Ring.Client.windowFile 3
    (List.drop 2 (Library.Ring.Client.body Library.Ring.window))

Theseus.Library.Ring.Client.entryWeighted :
  Library.Ring.Client.Entry Library.Ring.weighted Library.Ring.Client.weightedFile 4
    (List.drop 2 (Library.Ring.Client.body Library.Ring.weighted))

Theseus.Library.Ring.Client.literalsWindow :
  List.drop 3 (Library.Ring.Client.body Library.Ring.window) =
    Library.Ring.Client.literals Library.Ring.Client.windowFile 7 [10, 20, 30, 40] ++
      List.drop 7 (Library.Ring.Client.body Library.Ring.window)

Theseus.Library.Ring.Client.start {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {file : String}
  {n : Nat} {tail : List Stmt} {answer : Int} (api : Library.Ring.Spec p V A)
  (entry : Library.Ring.Client.Entry p file n tail) (pos : 0 < n) (size : n ≤ 2 ^ 30)
  (next :
    ∀ (γ : Iris.GName) (m : Memory),
      Library.Ring.Client.Context n m →
        A.held (Library.Ring.Client.fresh n) m →
          V.live (Library.Ring.Client.fresh n).site n m →
            m.blocks.size = 12 →
              Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n [] ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest tail) [] m) (Library.Ring.Client.fresh n).events
                  (Library.Ring.Client.post answer)) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Ring.Client.callLiteral {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {f : Library.Ring.Fresh} {m : Memory} {x : Int} {γ : Iris.GName} {k : Code} {vs : Stack} {id : String}
  (api : Library.Ring.Operations p V) (held : A.held f m) (live : V.live f.site n m)
  (name : m.lookup id = Except.ok (Value.loc f.site.loc)) (phase : Logic.Object.Ordinary k) (xs : List Int)
  (fit : Logic.Fits x) (room : m.blocks.size + 1 + Library.Ring.pushCost n xs ≤ 2 ^ 31) (loc arg : String) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Library.Ring.Client.literalCall loc arg id x) :: k) vs m.enter)
    m.enter (V.own f.site n γ xs) k vs fun e out ev =>
    iprop(V.afterPush f.site n γ xs (Library.ScalarTemporary.addr m) 0 x (Library.ScalarTemporary.active m x) e out ev ∗
        Logic.Indexed.owner γ m.blocks.size Storage.auto Ty.int 1)

Theseus.Library.Ring.Client.pushLiteral {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {f : Library.Ring.Fresh} {m : Memory} {x : Int} {γ : Iris.GName} {k : Code} {vs : Stack} {id : String}
  (api : Library.Ring.Operations p V) (recover : Library.Ring.Recover V A) (held : A.held f m)
  (live : V.live f.site n m) (name : m.lookup id = Except.ok (Value.loc f.site.loc)) (phase : Logic.Object.Ordinary k)
  (xs : List Int) (fit : Logic.Fits x) (room : m.blocks.size + 1 + Library.Ring.pushCost n xs ≤ 2 ^ 31)
  (loc arg : String) :
  Logic.Indexed.Rule γ p (State.live (Instr.exec (Library.Ring.Client.literalPush loc arg id x) :: k) vs m) m
    (V.own f.site n γ xs) k vs fun e out ev =>
    iprop(⌜e = Logic.Exit.fall ∧
            ev = Library.Ring.pushEvents (Library.ScalarTemporary.active m x) n xs ∧
              V.live f.site n out ∧
                A.held f out ∧
                  Logic.Indexed.Changes m out (1 + Library.Ring.pushCost n xs) (Library.Ring.pushWrites f.site n xs)⌝ ∗
        V.own f.site n γ (Library.Ring.Model.window n xs x))

Theseus.Library.Ring.Client.pushMany {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {m : Memory} {γ : Iris.GName} (api : Library.Ring.Operations p V) (recover : Library.Ring.Recover V A)
  (ts xs : List Int) (row : Nat) (file : String) (tail : List Stmt) (ctx : Library.Ring.Client.Context n m)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (fits : ∀ (x : Int), x ∈ ts → Logic.Fits x) (room : m.blocks.size + Library.Ring.Client.expense n xs ts ≤ 2 ^ 31)
  (hist : Logic.Word) (Φ : Logic.Post)
  (next :
    ∀ (out : Memory) (h : Logic.Word),
      Library.Ring.Client.Context n out →
        A.held (Library.Ring.Client.fresh n) out →
          V.live (Library.Ring.Client.fresh n).site n out →
            out.blocks.size = m.blocks.size + Library.Ring.Client.expense n xs ts →
              Logic.Indexed.heap γ out ∗
                  Library.Ring.Client.rights V γ n (List.foldl (Library.Ring.Model.window n) xs ts) ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest tail) [] out) h Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n xs ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.literals file row ts ++ tail)) [] m) hist Φ
```

## Independent callers of the search contracts

```lean
Theseus.Library.Search.RangeSite.prepare {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {p : Program} (layout : Library.Search.RangeLayout d) (nz : f.bs.size ≠ 0)
  (space : f.bs.size + 4 ≤ 2 ^ 31) :
  (f.site d).destination.beginRecord (Library.Search.Source.rangeRecord d).fields (some d.rangeTy) p.records none none
      false (some (f.site d).loc) =
    Except.ok (f.stage d r 0, Value.loc (f.site d).loc)

Theseus.Library.Search.RangeSite.write {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {u : Library.Search.Field} (layout : Library.Search.RangeLayout d) (nz : f.bs.size ≠ 0)
  (rt : (f.site d).before.constantFloor = none) :
  (f.stage d r (u.number - 1)).initField (Value.loc f.loc)
      { id := Library.Search.Field.name d u, ty := Library.Search.Field.ty d u }
      (Value.num (Library.Search.Field.value r u)) =
    Except.ok (f.stage d r u.number)

Theseus.Library.Search.RangeSite.declare {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {p : Program} {l : Library.Search.Locations}
  (record : List.find? (fun x => x.name == d.rangeName) p.records = some (Library.Search.Source.rangeRecord d))
  (layout : Library.Search.RangeLayout d) (nz : f.bs.size ≠ 0) (space : f.bs.size + 4 ≤ 2 ^ 31)
  (rt : (f.site d).before.constantFloor = none) (first : r.first < 2 ^ 32) (last : r.last < 2 ^ 32)
  (fit : d.kind.fits r.key) : Logic.Exec p (Library.Search.rangeDecl d f.id r l) (f.site d).before (f.after d r)

Theseus.Library.Search.RangeSite.cleanup {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {n : Nat} {p : Program} {k : Code} {vs : Stack} (nz : f.bs.size ≠ 0) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc f.loc) :: k) vs (f.entry d r n))
    (State.live k vs (f.released d n))

Theseus.Library.Search.RangeSite.grant {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {γ : Iris.GName} (nz : f.bs.size ≠ 0) (rt : (f.site d).before.constantFloor = none) :
  Logic.Indexed.heap γ (f.site d).before ⊢ |==> (Logic.Indexed.heap γ (f.after d r) ∗ Logic.tickets γ (f.owned d r))

Theseus.Library.Search.RangeSite.collect {f : Library.Search.RangeSite} {d : Library.Search.Template}
  {r : Library.Search.Request} {γ : Iris.GName} {n : Nat} (rt : (f.site d).before.constantFloor = none) :
  Logic.Indexed.heap γ (f.entry d r n) ∗ Logic.tickets γ (f.owned d r) ⊢ |==> Logic.Indexed.heap γ (f.released d n)

Theseus.Library.Search.Caller.start {p : Program} {a : Library.Search.Caller.Input} {f : Library.Search.Caller.File}
  (entry : Library.Search.Caller.Entry f a p) (ok : Library.Search.Caller.Conditions f a)
  (next :
    ∀ (γ : Iris.GName),
      Logic.Indexed.heap γ (Library.Search.Caller.ready f a) ∗
          Library.Search.values γ ok.window 0 a.full ∗ Library.Search.Caller.receipts γ f a ⊢
        Logic.wp p (State.live (Library.Search.Caller.returnCode f a) [] (Library.Search.Caller.ready f a)) []
          (Library.Search.Caller.finish a)) :
  Logic.VerifiedMain p (fun x => x = ↑a.answer) fun x => False

Theseus.Library.Search.Caller.reclaimed (f : Library.Search.Caller.File) (a : Library.Search.Caller.Input) (n : Nat) :
  (Library.Search.Caller.afterRange f a n).leave.scopes = [{ }] ∧
    ∀ (j : Nat) (b : Block), (Library.Search.Caller.afterRange f a n).leave.blocks[j]? ≠ some (some b)

Theseus.Library.Search.Caller.cleanup {f : Library.Search.Caller.File} {a : Library.Search.Caller.Input} {n : Nat}
  {γ : Iris.GName} (ok : Library.Search.Caller.Conditions f a) :
  Logic.Indexed.heap γ (Library.Search.Caller.returned f a n) ∗
      Library.Search.values γ ok.window 0 a.full ∗ Library.Search.Caller.receipts γ f a ⊢
    |==> Logic.Indexed.heap γ (Library.Search.Caller.afterRange f a n).leave

Theseus.Library.Search.Caller.leave {p : Program} {γ : Iris.GName} {a : Library.Search.Caller.Input}
  {f : Library.Search.Caller.File} {n : Nat} (ok : Library.Search.Caller.Conditions f a) :
  Logic.Indexed.heap γ (Library.Search.Caller.returned f a n) ∗
      Library.Search.values γ ok.window 0 a.full ∗ Library.Search.Caller.receipts γ f a ⊢
    Logic.wp p
      (State.live (Library.Search.Caller.afterCall f) [Value.num ↑a.answer] (Library.Search.Caller.returned f a n)) []
      (Library.Search.Caller.finish a)

Theseus.Library.Search.Caller.use_search {p : Program} {γ : Iris.GName} {a : Library.Search.Caller.Input}
  {f : Library.Search.Caller.File} (ok : Library.Search.Caller.Conditions f a) (spec : Library.Search.Spec p a.d) :
  Logic.Indexed.heap γ (Library.Search.Caller.ready f a) ∗
      Library.Search.values γ ok.window 0 a.full ∗ Library.Search.Caller.receipts γ f a ⊢
    Logic.wp p (State.live (Library.Search.Caller.returnCode f a) [] (Library.Search.Caller.ready f a)) []
      (Library.Search.Caller.finish a)

Theseus.Library.Search.Caller.verify {p : Program} {f : Library.Search.Caller.File} {a : Library.Search.Caller.Input}
  (entry : Library.Search.Caller.Entry f a p) (ok : Library.Search.Caller.Conditions f a)
  (spec : Library.Search.Spec p a.d) : Logic.VerifiedMain p (fun x => x = ↑a.answer) fun x => False

Theseus.Library.Search.entryPointer :
  Library.Search.Caller.Entry Library.Search.pointerFile Library.Search.pointerInput Library.Search.pointer

Theseus.Library.Search.entryCursor :
  Library.Search.Caller.Entry Library.Search.cursorFile Library.Search.cursorInput Library.Search.cursor

Theseus.Library.Search.verifiedPointer : Logic.VerifiedMain Library.Search.pointer (fun x => x = 1) fun x => False

Theseus.Library.Search.verifiedCursor : Logic.VerifiedMain Library.Search.cursor (fun x => x = 2) fun x => False

Theseus.Library.Search.safePointer : Logic.NormalResult Library.Search.pointer 1

Theseus.Library.Search.safeCursor : Logic.NormalResult Library.Search.cursor 2

Theseus.Library.Search.exactPointer (o : Outcome) : OutcomeOf Library.Search.pointer o ↔ o = Outcome.normal 1

Theseus.Library.Search.exactCursor (o : Outcome) : OutcomeOf Library.Search.cursor o ↔ o = Outcome.normal 2

Theseus.Library.Search.reject_late : ¬Logic.VerifiedMain Library.Search.pointer (fun x => x = 2) fun x => False

Theseus.Library.Search.reject_outside : ¬Logic.VerifiedMain Library.Search.cursor (fun x => x = 0) fun x => False
```

## Argument order, copy schedules and rollback

```lean
Theseus.Logic.Segment.reorder {p : Program} {i : Info} {fn : String} {order order' : List Nat} {k : Code}
  {stack stack' : Stack} {m : Memory} {stop : State} {word : List RollbackTrace.Event}
  (run : Logic.Segment p (State.live (Instr.invoke i fn order :: k) stack m) stop word)
  (step : State.live (Instr.invoke i fn order :: k) stack m ≠ stop) (same : gather order' stack' = gather order stack) :
  Logic.Segment p (State.live (Instr.invoke i fn order' :: k) stack' m) stop word

Theseus.Logic.Segment.call2 {p : Program} {i : Info} {fn : String} {k : Code} {vs : Stack} {m : Memory} {stop : State}
  {word : List RollbackTrace.Event} {a b : Expr} {x y : Value}
  (run : Logic.Segment p (State.live (Instr.invoke i fn [0, 1] :: k) (y :: x :: vs) m) stop word)
  (step : State.live (Instr.invoke i fn [0, 1] :: k) (y :: x :: vs) m ≠ stop) (left : Logic.Eval p a m x m)
  (right : Logic.Eval p b m y m) : Logic.Segment p (State.live (Instr.eval (Expr.call i fn [a, b]) :: k) vs m) stop word

Theseus.Library.Mini.Source.grow_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.growName) p.funcs = some Library.Mini.Source.grow

Theseus.Library.Mini.Copy.Passed.snoc {n : Nat} {b c : Library.Mini.Budget} (h : Library.Mini.Copy.Passed b n c)
  (a : c.allocations ≠ 0) (x : c.copies ≠ 0) : Library.Mini.Copy.Passed b (n + 1) (Library.Mini.Append.nextBudget c)

Theseus.Library.Mini.Copy.Passed.balance {n : Nat} {b c : Library.Mini.Budget} (h : Library.Mini.Copy.Passed b n c) :
  Library.Mini.Copy.Debited b.allocations n c.allocations ∧
    Library.Mini.Copy.Debited b.copies n c.copies ∧ c.destroyed = b.destroyed

Theseus.Library.Mini.Copy.Frame.context {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} (f : Library.Mini.Copy.Frame m s q t u j b) : Library.Mini.Context m s q

Theseus.Library.Mini.Copy.Frame.advance {m out : Memory} {s t : Library.Mini.Site} {q u v : Library.Mini.State}
  {n j d : Nat} {b c : Library.Mini.Budget} (f : Library.Mini.Copy.Frame m s q t u j b)
  (eff : Library.Added m out (7 * n + d) (Library.Mini.Copy.writes t u j) (Library.Mini.inside v.items))
  (start : List.take u.size v.items = u.items) (size : v.size = u.size + n) (table : v.table = u.table)
  (cap : v.cap = u.cap)
  (fresh : ∀ (r : Nat), Library.Mini.inside v.items r → Library.Mini.inside u.items r ∨ m.blocks.size ≤ r)
  (tmp : Library.Mini.Ready out t v) (plan : Library.Mini.PlanAt out q.plan c) (legal : c.Legal)
  (shared : v.plan = q.plan) (bound : v.size ≤ q.size) (values : v.contents = List.take v.size q.contents)
  (slot :
    Logic.Indexed.Slot out { block := j } (Library.Mini.Copy.index v.size) 0 Ty.int Phase.live (Value.num ↑v.size)) :
  Library.Mini.Copy.Progress m out s q t u v j c n d

Theseus.Library.Mini.Copy.Progress.prepend {m mid out : Memory} {s t : Library.Mini.Site} {q u v w : Library.Mini.State}
  {n j d : Nat} {b c : Library.Mini.Budget} (f : Library.Mini.Copy.Frame m s q t u j b)
  (a : Library.Mini.Copy.Progress m mid s q t u v j c 1 0) {final : Library.Mini.Budget}
  (z : Library.Mini.Copy.Progress mid out s q t v w j final n d) :
  Library.Mini.Copy.Progress m out s q t u w j final (n + 1) d

Theseus.Library.Mini.Copy.Frame.guard {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} (f : Library.Mini.Copy.Frame m s q t u j b) :
  Logic.Eval p Library.Mini.Source.copyGuard m (boolean (decide (u.size < q.size))) m

Theseus.Library.Mini.Copy.Frame.entry {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} (f : Library.Mini.Copy.Frame m s q t u j b)
  (borrow : q.Borrow u.size x) :
  Library.Mini.Tracked.Members m.enter u.plan x ∧ Logic.Fits x.value ∧ ∀ (r : Nat), x.owns r → ¬u.plan.owns r

Theseus.Library.Mini.Copy.call {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} {k : Code} {vs : Stack} {stop : State}
  (f : Library.Mini.Copy.Frame m s q t u j b) (borrow : q.Borrow u.size x)
  (ne : Library.Mini.Copy.invoke m t x k vs ≠ stop) (run : Logic.To p (Library.Mini.Copy.invoke m t x k vs) stop) :
  Logic.To p (State.live (Instr.exec Library.Mini.Source.copyStep :: Library.Mini.Copy.again :: k) vs m) stop

Theseus.Library.Mini.Copy.refusal {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j d : Nat} {b c : Library.Mini.Budget} {x : Library.Mini.Item} {k : Code} {vs : Stack} {code : Int}
  (f : Library.Mini.Copy.Frame m s q t u j b) (borrow : q.Borrow u.size x) (stop : Library.Mini.Copy.Refused b d code c)
  (run :
    Library.Mini.Append.unwind p (Library.Mini.Copy.invoke m t x k vs) m.enter t u c d code (Library.Mini.Copy.tail k)
      vs) :
  Library.Mini.Copy.Run p (State.live (Instr.exec Library.Mini.Source.copyStep :: Library.Mini.Copy.again :: k) vs m) m
    s q t u j b k vs

Theseus.Library.Mini.Copy.stop {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j d : Nat} {b c : Library.Mini.Budget} {x : Library.Mini.Item} {k : Code} {vs : Stack} {code : Int}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Copy.Frame m s q t u j b) (borrow : q.Borrow u.size x)
  (halt : Library.Mini.Copy.Refused b d code c) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false) (room : m.blocks.size + 8 ≤ 2 ^ 31) :
  Library.Mini.Copy.Run p (State.live (Instr.exec Library.Mini.Source.copyStep :: Library.Mini.Copy.again :: k) vs m) m
    s q t u j b k vs

Theseus.Library.Mini.Copy.increment {p : Program} {mid : Memory} {u : Library.Mini.State} {j : Nat}
  (slot :
    Logic.Indexed.Slot mid { block := j } (Library.Mini.Copy.index u.size) 0 Ty.int Phase.live (Value.num ↑u.size))
  (name : mid.lookup "d20" = Except.ok (Value.loc { block := j })) (room : u.size < Library.Mini.limit) :
  Logic.Exec p Library.Mini.Source.copyInc mid (Library.Mini.Copy.next mid j u.size)

Theseus.Library.Mini.Copy.inc {p : Program} {m mid : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} {x : Library.Mini.Item} (f : Library.Mini.Copy.Frame m s q t u j b)
  (borrow : q.Borrow u.size x)
  (change : Library.Added m.enter mid 7 (u.touches t) (Library.Mini.Append.nextItem m x).owns)
  (ready : Library.Mini.Ready mid t (u.push (Library.Mini.Append.nextItem m x)))
  (paid : Library.Mini.PlanAt mid u.plan (Library.Mini.Append.nextBudget b)) :
  have out := Library.Mini.Copy.next mid j u.size;
  (Logic.Indexed.Changes mid out 0 fun x => j = x) ∧
    Logic.Indexed.Slot out { block := j } (Library.Mini.Copy.index (u.size + 1)) 0 Ty.int Phase.live
        (Value.num ↑(u.size + 1)) ∧
      Library.Mini.Ready out t (u.push (Library.Mini.Append.nextItem m x)) ∧
        Library.Mini.PlanAt out q.plan (Library.Mini.Append.nextBudget b) ∧
          Logic.Exec p Library.Mini.Source.copyInc mid out

Theseus.Library.Mini.Copy.leave {p : Program} {m mid : Memory} {k : Code} {vs : Stack}
  (scopes : mid.scopes = m.enter.scopes) :
  Logic.To p (State.live (Instr.leave :: Library.Mini.Copy.again :: k) vs mid)
    (State.live (Library.Mini.Copy.test ++ k) vs { blocks := mid.blocks, scopes := m.scopes })

Theseus.Library.Mini.Copy.extend {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} (f : Library.Mini.Copy.Frame m s q t u j b)
  (borrow : q.Borrow u.size x) :
  (u.push (Library.Mini.Append.nextItem m x)).contents =
    List.take (u.push (Library.Mini.Append.nextItem m x)).size q.contents

Theseus.Library.Mini.Copy.step {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Copy.Frame m s q t u j b) (borrow : q.Borrow u.size x)
  (ok : b.allocations ≠ 0) (available : b.copies ≠ 0) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 7 ≤ 2 ^ 31) :
  ∃ out,
    Library.Mini.Copy.Progress m out s q t u (u.push (Library.Mini.Append.nextItem m x)) j
        (Library.Mini.Append.nextBudget b) 1 0 ∧
      Logic.To p (State.live (Instr.exec Library.Mini.Source.copyStep :: Library.Mini.Copy.again :: k) vs m)
        (State.live (Library.Mini.Copy.test ++ k) vs out)

Theseus.Library.Mini.Copy.traverse {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 1 ≤ 2 ^ 31) :
  Library.Mini.Copy.Run p (State.live (Library.Mini.Copy.test ++ k) vs m) m s q t u j b k vs

Theseus.Library.Mini.Copy.loop {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State} {j : Nat}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 1 ≤ 2 ^ 31) :
  Library.Mini.Copy.Run p (State.live (Instr.exec Library.Mini.Source.copyLoop :: k) vs m) m s q t u j b k vs

Theseus.Library.Mini.Copy.complete {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 1 ≤ 2 ^ 31)
  (a : b.allocations < 0 ∨ ↑q.size - ↑u.size ≤ b.allocations) (x : b.copies < 0 ∨ ↑q.size - ↑u.size ≤ b.copies) :
  ∃ out v c,
    Library.Mini.Copy.Passed b (q.size - u.size) c ∧
      Library.Mini.Copy.Progress m out s q t u v j c (q.size - u.size) 0 ∧
        v.contents = q.contents ∧
          Logic.To p (State.live (Instr.exec Library.Mini.Source.copyLoop :: k) vs m) (State.live k vs out)

Theseus.Library.Mini.Copy.allocation_failure {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {j n : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Copy.Frame m s q t u j b)
  (phase : Logic.Object.Ordinary k) (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 1 ≤ 2 ^ 31) (budget : b.allocations = ↑n) (copies : b.copies < 0)
  (strict : u.size + n < q.size) :
  ∃ out v,
    Library.Mini.Copy.Progress m out s q t u v j { allocations := 0, copies := b.copies, destroyed := b.destroyed } n
        2 ∧
      Logic.To p (State.live (Instr.exec Library.Mini.Source.copyLoop :: k) vs m)
        (State.live (Instr.propagate (Library.Catch.object out.blocks.size) :: Library.Mini.Copy.again :: k) vs
          (Library.Dynamic.install out (Library.Dynamic.Rollback.errorBlock 71)))

Theseus.Library.Mini.Copy.copy_failure {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j n : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 1 ≤ 2 ^ 31) (alloc : b.allocations < 0) (budget : b.copies = ↑n)
  (strict : u.size + n < q.size) :
  ∃ out v,
    Library.Mini.Copy.Progress m out s q t u v j { allocations := b.allocations, copies := 0, destroyed := b.destroyed }
        n 7 ∧
      Logic.To p (State.live (Instr.exec Library.Mini.Source.copyLoop :: k) vs m)
        (State.live (Instr.propagate (Library.Catch.object out.blocks.size) :: Library.Mini.Copy.again :: k) vs
          (Library.Dynamic.install out (Library.Dynamic.Rollback.errorBlock 72)))

Theseus.Library.Mini.Copy.dropIndex {p : Program} {m : Memory} {j i : Nat} {k : Code} {vs : Stack}
  (slot : Logic.Indexed.Slot m { block := j } (Library.Mini.Copy.index i) 0 Ty.int Phase.live (Value.num ↑i)) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc { block := j }) :: k) vs m)
    (State.live k vs (Library.Dynamic.released m j))

Theseus.Library.Mini.Copy.actions {m : Memory} {j i : Nat} {t : Library.Mini.Site} {u : Library.Mini.State}
  (scope : Library.Mini.Copy.ScopeOf m t j)
  (slot : Logic.Indexed.Slot m { block := j } (Library.Mini.Copy.index i) 0 Ty.int Phase.live (Value.num ↑i))
  (tmp : Library.Mini.Ready m t u) (ne : j ≠ t.root) :
  m.actions = [("", Value.loc { block := j }), (Library.Mini.dtorName, Value.loc t.loc)]

Theseus.Library.Mini.Copy.expire {p : Program} {m : Memory} {j root : Nat} {k : Code} {vs : Stack} {sc : Scope}
  {rest : List Scope} (scopes : m.scopes = sc :: rest) (owned : sc.owned = [j, root]) (dead : m.blocks[j]? = some none)
  (gone : m.blocks[root]? = some none) :
  Logic.To p (State.live (Instr.expire :: k) vs m) (State.live k vs { blocks := m.blocks, scopes := rest })

Theseus.Library.Mini.Copy.Frame.dropTemp {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {code : Int} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (room : m.blocks.size + 1 + 2 * u.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p
        (State.live
          (Instr.destroy "" (Value.loc { block := j }) :: Instr.destroy Library.Mini.dtorName (Value.loc t.loc) :: k) vs
          (Library.Mini.Copy.raised m code))
        (State.live k vs out) (t.entry :: Library.Mini.releases u.items) ∧
      Library.Mini.Copy.Dropped m out s q t u j b code

Theseus.Library.Mini.Copy.Frame.unwind {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j : Nat} {b : Library.Mini.Budget} {k rest : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (room : m.blocks.size + 1 + 2 * u.size + 2 ≤ 2 ^ 31)
  (next : nextUnwind (Library.Catch.object m.blocks.size) k = UnwindTarget.cleanup [Instr.leave] rest)
  (scope : Library.Mini.Copy.ScopeOf m t j) (code : Int) :
  have ex := Library.Catch.object m.blocks.size;
  ∃ out,
    Logic.Segment p
        (State.live (Instr.propagate ex :: Library.Mini.Copy.again :: k) vs (Library.Mini.Copy.raised m code))
        (State.live (Instr.expire :: Instr.propagate ex :: rest) vs out) (t.entry :: Library.Mini.releases u.items) ∧
      Library.Mini.Copy.Dropped m out s q t u j b code

Theseus.Library.Mini.Copy.rollback {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {j n : Nat} {b : Library.Mini.Budget} {k rest : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Copy.Frame m s q t u j b) (phase : Logic.Object.Ordinary k)
  (safe : ∀ (i : Nat), escapesCleanup (Library.Catch.object i) k = false)
  (room : m.blocks.size + 7 * (q.size - u.size) + 2 * q.size + 10 ≤ 2 ^ 31) (alloc : b.allocations < 0)
  (budget : b.copies = ↑n) (strict : u.size + n < q.size)
  (target : ∀ (i : Nat), nextUnwind (Library.Catch.object i) k = UnwindTarget.cleanup [Instr.leave] rest)
  (scope : Library.Mini.Copy.ScopeOf m t j) :
  ∃ mid out v,
    Library.Mini.Copy.Progress m mid s q t u v j { allocations := b.allocations, copies := 0, destroyed := b.destroyed }
        n 7 ∧
      Logic.Segment p (State.live (Instr.exec Library.Mini.Source.copyLoop :: k) vs m)
          (State.live (Instr.expire :: Instr.propagate (Library.Catch.object mid.blocks.size) :: rest) vs out)
          (t.entry :: Library.Mini.releases v.items) ∧
        Library.Mini.Copy.Dropped mid out s q t v j
            { allocations := b.allocations, copies := 0, destroyed := b.destroyed } 72 ∧
          v.contents = List.take (u.size + n) q.contents ∧
            (∀ (i : Nat) (x : Library.Mini.Item), q.Borrow i x → Library.Mini.ItemAt out q.plan x) ∧
              ∀ (r : Nat), Library.Mini.inside v.items r → out.blocks[r]? = some none
```

## Growth frames and vector ownership transfers

```lean
Theseus.Library.Mini.Grow.prior {m : Memory} {s : Library.Mini.Site} {n j : Nat} {last : Addr}
  (lt : j < m.blocks.size) : (Library.Mini.Grow.frame m s n last).blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Grow.ready {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr} {q : Library.Mini.State}
  (h : Library.Mini.Ready m s q) : Library.Mini.Ready (Library.Mini.Grow.frame m s n last) s q

Theseus.Library.Mini.Grow.receiver {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr} {q : Library.Mini.State}
  (h : Library.Mini.Ready m s q) : Library.Mini.Context (Library.Mini.Grow.frame m s n last) s q

Theseus.Library.Mini.Grow.capacity {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  (rt : m.constantFloor = none) :
  Logic.Indexed.Slot (Library.Mini.Grow.frame m s n last) { block := m.blocks.size + 1 }
    (Library.Method.param Ty.int (Value.num ↑n)) 0 Ty.int Phase.live (Value.num ↑n)

Theseus.Library.Mini.Grow.pointer {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  (rt : m.constantFloor = none) :
  Logic.Indexed.Slot (Library.Mini.Grow.frame m s n last) { block := m.blocks.size + 2 }
    (Library.Method.param Library.Mini.ptrTy (Value.ptr last)) 0 Library.Mini.ptrTy Phase.live (Value.ptr last)

Theseus.Library.Mini.Grow.enterFunction_eq {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {q : Library.Mini.State} {p : Program} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (room : m.blocks.size + 3 ≤ 2 ^ 31) :
  enterFunction p Library.Mini.growName [Value.ptr s.loc, Value.num ↑n, Value.ptr last] k vs m =
    Except.ok
      (State.live (Instr.exec Library.Mini.Source.grow.body :: Instr.endCall Library.Mini.growName Ty.void :: k) vs
        (Library.Mini.Grow.frame m s n last))

Theseus.Library.Mini.Grow.enter {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr} {q : Library.Mini.State}
  {p : Program} {k : Code} {vs stack : Stack} {order : List Nat} {i : Info}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr last], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 3 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.growName order :: k) stack m)
    (State.live
      (List.map Instr.exec Library.Mini.Source.growBody ++
        Instr.leave :: Instr.endCall Library.Mini.growName Ty.void :: k)
      vs (Library.Mini.Grow.frame m s n last).enter)

Theseus.Library.Mini.Grow.Returning.dead {m out : Memory} {s : Library.Mini.Site} {n j : Nat} {last : Addr}
  (h : Library.Mini.Grow.Returning m s n last out) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size + 3) :
  (Library.Mini.Grow.close m out).blocks[j]? = some none

Theseus.Library.Mini.Grow.Returning.leave {m out : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  (h : Library.Mini.Grow.Returning m s n last out) : out.actions = [] ∧ out.leave = Library.Mini.Grow.close m out

Theseus.Library.Mini.Grow.Returning.normal {m out : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {p : Program} {k : Code} {vs : Stack} (h : Library.Mini.Grow.Returning m s n last out) :
  Logic.To p (State.live (Instr.endCall Library.Mini.growName Ty.void :: k) vs out)
    (State.live k (Value.unit :: vs) (Library.Mini.Grow.close m out))

Theseus.Library.Mini.Grow.Returning.unwind {m out : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {p : Program} {k : Code} {vs : Stack} {ex : ExceptionObject} (h : Library.Mini.Grow.Returning m s n last out) :
  Logic.To p (State.live (Instr.propagate ex :: Instr.endCall Library.Mini.growName Ty.void :: k) vs out)
    (State.live (Instr.propagate ex :: k) vs (Library.Mini.Grow.close m out))

Theseus.Library.Mini.Grow.close_kept {m out : Memory} {s : Library.Mini.Site} {n j : Nat} {last : Addr}
  (lt : j < m.blocks.size) (keep : out.blocks[j]? = (Library.Mini.Grow.frame m s n last).blocks[j]?) :
  (Library.Mini.Grow.close m out).blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Grow.close_Ready {m out : Memory} {t : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (h : Library.Mini.Ready out t q phase) (rt : m.constantFloor = none)
  (free : ∀ (j : Nat), m.blocks.size ≤ j → j < m.blocks.size + 3 → ¬q.touches t j) :
  Library.Mini.Ready (Library.Mini.Grow.close m out) t q phase

Theseus.Library.Mini.Grow.close_plan {m out : Memory} {b : Library.Mini.Budget} {r : Library.Mini.Plan}
  (h : Library.Mini.PlanAt out r b) (rt : m.constantFloor = none)
  (free : ∀ (j : Nat), m.blocks.size ≤ j → j < m.blocks.size + 3 → ¬r.owns j) :
  Library.Mini.PlanAt (Library.Mini.Grow.close m out) r b

Theseus.Library.Mini.Growth.new_slots {g : Library.Mini.Growth} {b : Library.Mini.Budget} {p : Program}
  (h : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (legal : g.cap ≤ Library.Mini.limit) :
  Logic.Eval p Library.Mini.Source.newSlots (g.charged b) (Value.ptr g.state.ptr) (g.allocated b)

Theseus.Library.Mini.Growth.assign_step {g : Library.Mini.Growth} {b : Library.Mini.Budget} {p : Program}
  (h : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (legal : g.cap ≤ Library.Mini.limit) :
  Logic.Exec p Library.Mini.Growth.assign (g.charged b) (g.stored b)

Theseus.Library.Mini.Growth.stored_table {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ Library.Mini.limit) :
  Library.Mini.LiveTable (g.stored b) g.table (Library.Dynamic.PointerArray.empty Library.Mini.trackedTy g.cap) [] g.cap

Theseus.Library.Mini.Growth.result_ready {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ Library.Mini.limit) :
  Library.Mini.Ready (g.result b) g.f.site g.state

Theseus.Library.Mini.Growth.result_plan {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt g.f.before g.r b) :
  Library.Mini.PlanAt (g.result b) g.r (b.spend Library.Mini.Charge.allocation)

Theseus.Library.Mini.Growth.created {g : Library.Mini.Growth} {b : Library.Mini.Budget}
  (h : Library.Mini.PlanAt g.f.before g.r b) : g.Created (g.result b)

Theseus.Library.Mini.Growth.success {g : Library.Mini.Growth} {b : Library.Mini.Budget} {p : Program} {i : Info}
  {ref bound : Expr} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (plan : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 9 ≤ 2 ^ 31) (type : i.ty = Library.Mini.ty)
  (reference : Logic.Eval p ref g.f.destination (Value.loc g.r.loc) g.f.destination)
  (count : Logic.Eval p bound g.f.destination (Value.num ↑g.cap) g.f.destination) (ordinary : Logic.Object.Ordinary k)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (limitOK : g.cap ≤ Library.Mini.limit) :
  Logic.To p (State.live (Instr.exec (g.stmt i ref bound) :: k) vs g.f.before) (State.live k vs (g.result b))

Theseus.Library.Mini.Growth.issue {g : Library.Mini.Growth} {m : Memory} {b : Library.Mini.Budget} {γ : Iris.GName}
  (plan : Library.Mini.PlanAt g.f.before g.r b) (built : g.Created m) (h : Library.Mini.Ready m g.f.site g.state)
  (next : Library.Mini.PlanAt m g.r (b.spend Library.Mini.Charge.allocation)) :
  Logic.Indexed.heap γ g.f.before ∗ Library.Mini.budget γ g.r b ⊢
    |==>
      (Logic.Indexed.heap γ m ∗
        Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ g.f.site g.state
          (b.spend Library.Mini.Charge.allocation))

Theseus.Library.Mini.Growth.constructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Growth.Constructor p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.Layout.replan {s : Library.Mini.Site} {q : Library.Mini.State} {m out : Memory} {phase : Phase}
  (l : Library.Mini.Layout m s q phase) (plan : Library.Mini.PlanLayout out q.plan)
  (keep : ∀ (j : Nat), q.owns s j → Library.Mini.Kept m out j) : Library.Mini.Layout out s q phase

Theseus.Library.Mini.sharing : Library.Mini.Shared Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.Source.move_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.moveName) p.funcs = some Library.Mini.Source.move

Theseus.Library.Mini.Source.assign_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.assignName) p.funcs = some Library.Mini.Source.assign

Theseus.Library.Mini.VectorAt.replace {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {phase : Phase}
  (v : Library.Mini.VectorAt m s q phase) (u : Library.Mini.Column) (r : Library.Mini.State) :
  Library.Mini.VectorAt (u.write m s q r) s (u.update q r) phase

Theseus.Library.Method.Returning.reclaimed {m out : Memory} {cls name id : String} {a ref : Addr} {W E : Nat → Prop}
  {d : Nat} (h : Library.Reclaim (Library.Method.body cls a (Library.Method.Arg.record id name ref) m) out d W E)
  (rt : m.constantFloor = none) (outside : ¬W m.blocks.size) :
  Library.Method.Returning m out cls a (Library.Method.Arg.record id name ref) ∧
    Library.Reclaim m (Library.Method.restored m out) (d + 1) W E

Theseus.Library.Method.Returning.returnValue {m out : Memory} {cls fn : String} {a : Addr} {p : Program} {k : Code}
  {vs : Stack} {e : Expr} {v : Value} {ty : Ty} {arg : Library.Method.Arg}
  (h : Library.Method.Returning m out cls a arg) (value : Logic.Eval p e out v out) :
  Logic.To p
    (State.live (Instr.exec (Stmt.ret (some e)) :: Instr.leave :: Instr.endCall fn ty :: Instr.barrier :: k) vs out)
    (State.live k (v :: vs) (Library.Method.restored m out))

Theseus.Library.Mini.Transfer.borrowed {q r : Library.Mini.State} {s t : Library.Mini.Site} {j : Nat}
  (shared : r.plan = q.plan) (apart : ∀ (j : Nat), q.owns s j → ¬r.owns t j)
  (obj : ∀ (j : Nat), t.owns j → ¬r.dynamic j) (external : ∀ (j : Nat), r.owns t j → ¬r.plan.owns j)
  (dyn : r.dynamic j) : ¬Library.Mini.Transfer.writes s t q j

Theseus.Library.Mini.Transfer.movedFrom {r : Library.Mini.State} {t : Library.Mini.Site} {j : Nat}
  (own : (Library.Mini.State.empty r.plan).touches t j) : r.touches t j

Theseus.Library.Mini.Transfer.reset {m : Memory} {t : Library.Mini.Site} {r : Library.Mini.State} {p : Program}
  {k : Code} {vs : Stack} {id : String} (v : Library.Mini.VectorAt m t r)
  (look : m.lookup id = Except.ok (Value.loc t.loc)) (d a n b c e : String) :
  ∃ out,
    Logic.To p (State.live (List.map Instr.exec (Library.Mini.Source.reset id d a n b c e) ++ k) vs m)
        (State.live k vs out) ∧
      Logic.Indexed.Changes m out 0 t.owns ∧ Library.Mini.VectorAt out t (Library.Mini.State.empty r.plan)

Theseus.Library.Mini.Transfer.take {m : Memory} {s t : Library.Mini.Site} {q r original : Library.Mini.State}
  {p : Program} {k : Code} {vs : Stack} (h : Library.Mini.Transfer.Access m s original q t r) :
  ∃ out,
    Logic.To p (State.live (List.map Instr.exec Library.Mini.Source.takeFields ++ k) vs m) (State.live k vs out) ∧
      Logic.Indexed.Changes m out 0 s.owns ∧ Library.Mini.Transfer.Access out s original r t r

Theseus.Library.Mini.Transfer.transfer {m : Memory} {s t : Library.Mini.Site} {q r original : Library.Mini.State}
  {p : Program} {k : Code} {vs : Stack} (h : Library.Mini.Transfer.Access m s original q t r) :
  ∃ out,
    Logic.To p
        (State.live (List.map Instr.exec (Library.Mini.Source.takeFields ++ Library.Mini.Source.assignReset) ++ k) vs m)
        (State.live k vs out) ∧
      (Logic.Indexed.Changes m out 0 fun j => s.owns j ∨ t.owns j) ∧
        Library.Mini.VectorAt out s r ∧ Library.Mini.VectorAt out t (Library.Mini.State.empty r.plan)

Theseus.Library.Mini.Transfer.start {m : Memory} {s t : Library.Mini.Site} {q r : Library.Mini.State} {p : Program}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} (link : Header.Linked Library.Mini.library p)
  (target : Library.Mini.Ready m s q) (donor : Library.Mini.Ready m t r)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc t.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.assignName order :: k) stack m)
    (State.live
      (Instr.choose Library.Mini.Source.compare.info [Instr.exec (Stmt.block Library.Mini.Source.assignSteps)]
          [Instr.exec Stmt.skip] ::
        Library.Mini.Transfer.result k)
      (boolean (s.root != t.root) :: vs) (Library.Mini.Transfer.localAt m s t))

Theseus.Library.Mini.Transfer.self {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} (link : Header.Linked Library.Mini.library p)
  (target : Library.Mini.Ready m s q) (hd : gather order stack = ([Value.ptr s.loc, Value.loc s.loc], vs))
  (ordinary : Logic.Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.assignName order :: k) stack m)
    (State.live k (Value.loc s.loc :: vs) (Library.Method.padded m 1))

Theseus.Library.Mini.Transfer.assign {m : Memory} {s t : Library.Mini.Site} {q r : Library.Mini.State}
  {b : Library.Mini.Budget} {p : Program} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (target : Library.Mini.Ready m s q) (donor : Library.Mini.Ready m t r)
  (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (shared : r.plan = q.plan)
  (apart : ∀ (j : Nat), q.owns s j → ¬r.owns t j) (hd : gather order stack = ([Value.ptr s.loc, Value.loc t.loc], vs))
  (ordinary : Logic.Object.Ordinary k) (space : m.blocks.size + 2 * q.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.invoke i Library.Mini.assignName order :: k) stack m)
        (State.live k (Value.loc s.loc :: vs) out) (Library.Mini.releases q.items) ∧
      Library.Reclaim m out (2 * q.size + 2) (Library.Mini.Transfer.writes s t q) q.dynamic ∧
        Library.Mini.Ready out s r ∧
          Library.Mini.Ready out t (Library.Mini.State.empty r.plan) ∧
            Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Transfer.expired {m out : Memory} {s t : Library.Mini.Site} {q r : Library.Mini.State} {cost : Nat}
  (target : Library.Mini.Ready m s q) (left : Library.Mini.Ready out s r)
  (right : Library.Mini.Ready out t (Library.Mini.State.empty r.plan)) (shared : r.plan = q.plan)
  (step : Library.Reclaim m out cost (Library.Mini.Transfer.writes s t q) q.dynamic) :
  Library.Mini.Expired m out q.dynamic

Theseus.Library.Mini.Transfer.kept {m out : Memory} {s t : Library.Mini.Site} {q r : Library.Mini.State} {cost : Nat}
  (donor : Library.Mini.Ready m t r) (shared : r.plan = q.plan) (apart : ∀ (j : Nat), q.owns s j → ¬r.owns t j)
  (step : Library.Reclaim m out cost (Library.Mini.Transfer.writes s t q) q.dynamic) {j : Nat} (own : r.dynamic j) :
  out.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Transfer.owners.exchange {γ : Iris.GName} {s t : Library.Mini.Site} {q r : Library.Mini.State}
  {m out : Memory} {b c : Library.Mini.Budget} {cost : Nat} (target : Library.Mini.Ready m s q)
  (donor : Library.Mini.Ready m t r) (plan : Library.Mini.PlanAt m q.plan b) (shared : r.plan = q.plan)
  (left : Library.Mini.Ready out s r) (right : Library.Mini.Ready out t (Library.Mini.State.empty r.plan))
  (budget' : Library.Mini.PlanAt out r.plan c)
  (independent : ∀ (j : Nat), r.owns s j → ¬(Library.Mini.State.empty r.plan).owns t j)
  (change : Library.Reclaim m out cost (Library.Mini.Transfer.writes s t q) q.dynamic) :
  Logic.Indexed.heap γ m ∗ Library.Mini.Transfer.owners Library.Mini.concrete Library.Mini.concretePlan γ s q t r b ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Library.Mini.Transfer.owners Library.Mini.concrete Library.Mini.concretePlan γ s r t
          (Library.Mini.State.empty r.plan) c)

Theseus.Library.Mini.Transfer.assignment {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Transfer.Assignment p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.Transfer.startCtor {f : Library.Mini.Fresh} {t : Library.Mini.Site} {r : Library.Mini.State}
  {p : Program} {k : Code} {vs : Stack} {i : Info} {arg : Expr} (link : Header.Linked Library.Mini.library p)
  (type : i.ty = Library.Mini.ty) (h : Library.Mini.Ready f.before t r)
  (ref : Logic.Eval p arg f.destination (Value.loc t.loc) f.destination) (space : f.bs.size + 6 ≤ 2 ^ 31) :
  ∃ mid,
    Logic.To p (State.live (Instr.exec (Library.Mini.Transfer.stmt f i arg) :: k) vs f.before)
        (State.live (f.next i k) vs mid) ∧
      Logic.Indexed.Changes (f.stage r 4) mid 1 t.owns ∧ Library.Mini.VectorAt mid t (Library.Mini.State.empty r.plan)

Theseus.Library.Mini.Transfer.construct {f : Library.Mini.Fresh} {t : Library.Mini.Site} {r : Library.Mini.State}
  {p : Program} {k : Code} {vs : Stack} {i : Info} {arg : Expr} (link : Header.Linked Library.Mini.library p)
  (type : i.ty = Library.Mini.ty) (h : Library.Mini.Ready f.before t r)
  (ref : Logic.Eval p arg f.destination (Value.loc t.loc) f.destination) (space : f.bs.size + 6 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.exec (Library.Mini.Transfer.stmt f i arg) :: k) vs f.before) (State.live k vs out) ∧
      Library.Mini.Transfer.Moved f t out ∧
        Library.Mini.Ready out f.site r ∧ Library.Mini.Ready out t (Library.Mini.State.empty r.plan)

Theseus.Library.Mini.Transfer.moved_exchange {γ : Iris.GName} {t : Library.Mini.Site} {r : Library.Mini.State}
  {f : Library.Mini.Fresh} {out : Memory} (donor : Library.Mini.Ready f.before t r)
  (step : Library.Mini.Transfer.Moved f t out) (left : Library.Mini.Ready out f.site r)
  (right : Library.Mini.Ready out t (Library.Mini.State.empty r.plan))
  (independent : ∀ (j : Nat), r.owns f.site j → ¬(Library.Mini.State.empty r.plan).owns t j) :
  Logic.Indexed.heap γ f.before ∗ Library.Mini.representation γ t r ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Library.Mini.Transfer.pair Library.Mini.concrete γ f.site r t (Library.Mini.State.empty r.plan))

Theseus.Library.Mini.Transfer.constructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Transfer.Constructor p Library.Mini.concrete
```

## Upstream iterator access and movement

```lean
Theseus.Library.Ring.at_ref {p : Program} {m : Memory} {a base : Addr} {b : Block} {head cap j : Nat} {k : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} (link : Header.Linked Library.Ring.library p)
  (h : Library.Ring.Receiver m a b Library.Ring.ringName) (direct : b.arraySite = none)
  (index : Library.Ring.Word m b Library.Ring.headId head)
  (capacity : Library.Ring.Word m b Library.Ring.capacityId cap) (pos : 0 < cap) (fits : head + j < 2 ^ 64)
  (data : Library.Ring.Data m b base) (range : Logic.Indexed.Range m base cap)
  (hd : gather order stack = ([Value.ptr a, Value.num ↑j], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 9 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.atName order :: k) stack m)
    (State.live k (Value.loc (Logic.Indexed.advance base (Library.Circular.slot cap head j)) :: vs)
      (Library.Method.padded m 9))
    (Library.Ring.atEvents m)

Theseus.Library.Ring.deref {p : Program} {m : Memory} {b c r : Block} {it : Library.Ring.IteratorSite}
  {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {j : Nat} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} (link : Header.Linked Library.Ring.library p) (h : Library.Ring.Cursor it m s.loc j b c)
  (read : Library.Ring.Readable s m q r) (head : q.head < q.capacity) (bound : q.count ≤ q.capacity)
  (limit : q.capacity ≤ 2 ^ 32) (valid : j < q.count) (hd : gather order stack = ([Value.ptr it.loc], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 10 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i Library.Ring.derefName order :: k) stack m)
    (State.live k (Value.loc (Logic.Indexed.advance s.base (Library.Circular.slot q.capacity q.head j)) :: vs)
      (Library.Method.padded m 10))
    (Library.Ring.derefEvents m)

Theseus.Library.Ring.Cursor.move {p : Program} {m : Memory} {a : Addr} {b c : Block} {it : Library.Ring.IteratorSite}
  {d : Library.Ring.Direction} {j count : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Ring.library p) (h : Library.Ring.Cursor it m a j b c)
  (allow : Library.Ring.Direction.allowed j count d) (bound : count ≤ 2 ^ 32)
  (hd : gather order stack = ([Value.ptr it.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i d.name order :: k) stack m)
    (State.live k (Value.loc it.loc :: vs)
      (Library.Method.padded (Library.Ring.Cursor.updated m it c (Library.Ring.Direction.next j d)) 1))

Theseus.Library.Ring.Cursor.assert_same {p : Program} {m : Memory} {a : Addr} {b c r u : Block}
  {it other : Library.Ring.IteratorSite} {j t : Nat} (left : Library.Ring.Cursor it m a j b c)
  (right : Library.Ring.Cursor other m a t r u) :
  Logic.Exec p Library.Ring.Source.assertSame (Library.Ring.Cursor.compareBody it other m)
    (Library.Ring.Cursor.compareBody it other m)

Theseus.Library.Ring.Cursor.equal {p : Program} {m : Memory} {a : Addr} {b c r u : Block}
  {it other : Library.Ring.IteratorSite} {j t : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Ring.library p) (left : Library.Ring.Cursor it m a j b c)
  (right : Library.Ring.Cursor other m a t r u)
  (hd : gather order stack = ([Value.ptr it.loc, Value.loc other.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Ring.equalName order :: k) stack m)
    (State.live k (boolean (↑j == ↑t) :: vs) (Library.Method.padded m 1))

Theseus.Library.Ring.Cursor.unequal {p : Program} {m : Memory} {a : Addr} {b c r u : Block}
  {it other : Library.Ring.IteratorSite} {j t : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Ring.library p) (left : Library.Ring.Cursor it m a j b c)
  (right : Library.Ring.Cursor other m a t r u)
  (hd : gather order stack = ([Value.ptr it.loc, Value.loc other.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Ring.unequalName order :: k) stack m)
    (State.live k (boolean (j != t) :: vs) (Library.Method.padded m 2))

Theseus.Library.Ring.View.restore {V : Library.Ring.View} {s : Library.Ring.Site} {n : Nat} {γ : Iris.GName}
  {xs : List Int} {d : Addr} {x : Int} : V.loan s n γ xs d x ⊢ V.own s n γ xs

Theseus.Library.Ring.Positioned.read {it : Library.Ring.IteratorSite} {m : Memory} {γ : Iris.GName} {a : Addr} {j : Nat}
  (h : Library.Ring.Positioned it m) :
  Logic.Indexed.heap γ m ∗ Library.Ring.position it γ a j ⊢ ⌜∃ b c, Library.Ring.Cursor it m a j b c⌝

Theseus.Library.Ring.lend {γ : Iris.GName} {j n : Nat} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {x : Int} {xs : List Int} (rep : Library.Circular.Represents q n xs) (access : xs[j]? = some x) :
  Library.Ring.ownBuffer s γ q ⊢
    Library.Ring.concrete.loan s n γ xs (Logic.Indexed.advance s.base (Library.Circular.slot q.capacity q.head j)) x

Theseus.Library.Ring.deref_spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Dereference p Library.Ring.concrete Library.Ring.iterator

Theseus.Library.Ring.move_spec {p : Program} (link : Header.Linked Library.Ring.library p)
  (dir : Library.Ring.Direction) : Library.Ring.Move p Library.Ring.concrete Library.Ring.iterator dir

Theseus.Library.Ring.compare_spec {p : Program} (link : Header.Linked Library.Ring.library p)
  (cmp : Library.Ring.Comparison) : Library.Ring.Compare p Library.Ring.concrete Library.Ring.iterator cmp

Theseus.Library.Ring.iteratorOps {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.IteratorOps p Library.Ring.concrete Library.Ring.iterator

Theseus.Library.Ring.Cursor.unique {it : Library.Ring.IteratorSite} {m : Memory} {a : Addr} {j t : Nat}
  {b c r u : Block} {a' : Addr} (one : Library.Ring.Cursor it m a j b c) (two : Library.Ring.Cursor it m a' t r u) :
  a = a' ∧ j = t

Theseus.Library.Ring.no_past_access (xs : List Int) (x : Int) :
  xs[xs.length]? ≠ some x ∧
    ¬Library.Ring.Direction.allowed xs.length xs.length Library.Ring.Direction.forward ∧
      ¬Library.Ring.Direction.allowed 0 xs.length Library.Ring.Direction.backward
```

## Generic elements, references and region exchange

```lean
Theseus.Logic.Iter.Live.index {m : Memory} {o : Logic.Iter.Owner} {p : Program} {info : Info} {l r : Expr} {j : Nat}
  (h : Logic.Iter.Live m o) (bound : j < o.size) (ptr : Logic.Eval p l m (Value.ptr (o.addr 0)) m)
  (idx : Logic.Eval p r m (Value.num ↑j) m) : Logic.Eval p (Expr.binary info "[]" l r) m (Value.loc (o.addr j)) m

Theseus.Logic.Indexed.Slot.same_block {m : Memory} {a d : Addr} {b : Block} {g : Nat} {t : Ty} {x y : Value}
  (left : Logic.Indexed.Slot m a b g t Phase.live x) (right : Logic.Indexed.Slot m d b g t Phase.live y)
  (same : d.block = a.block) (ne : a ≠ d) :
  Logic.Indexed.Slot (Logic.Indexed.put m a b y) d
    { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt, generation := b.generation,
      ty := b.ty, size := b.size, fill := b.fill, cells := b.cells.insert a.index y, scalarPrefix := b.scalarPrefix,
      variants := b.variants, fields := b.fields, position := b.position, destructor := b.destructor,
      recordBytes := b.recordBytes, elements := b.elements, pending := b.pending, arraySite := b.arraySite,
      rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot, zeroed := b.zeroed }
    g t Phase.live y

Theseus.Logic.Indexed.region.update {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {g i : Nat} {t : Ty}
  {xs : List Value} {x y : Value} (atIndex : xs[i]? = some x)
  (slot : Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g t Phase.live x) (typed : Logic.Indexed.Shape t y) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.region γ a g t xs ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.put m (Logic.Indexed.advance a i) b y) ∗
        Logic.Indexed.region γ a g t (xs.set i y))

Theseus.Logic.Indexed.region.changes {m : Memory} {a d : Addr} {b : Block} {g : Nat} {t : Ty} {x y : Value}
  {W : Nat → Prop} (left : Logic.Indexed.Slot m a b g t Phase.live x)
  (right : Logic.Indexed.Slot m d b g t Phase.live y) (same : d.block = a.block) (ne : a ≠ d) (allow : W a.block) :
  Logic.Indexed.Changes m (Logic.Indexed.region.swapped m a d b x y) 0 W

Theseus.Logic.Indexed.region.exchange {γ : Iris.GName} {m : Memory} {a : Addr} {b : Block} {g i j : Nat} {t : Ty}
  {xs : List Value} {x y : Value} (hx : xs[i]? = some x) (hy : xs[j]? = some y) (ne : i ≠ j)
  (left : Logic.Indexed.Slot m (Logic.Indexed.advance a i) b g t Phase.live x)
  (right : Logic.Indexed.Slot m (Logic.Indexed.advance a j) b g t Phase.live y) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.region γ a g t xs ⊢
    |==>
      (Logic.Indexed.heap γ
          (Logic.Indexed.region.swapped m (Logic.Indexed.advance a i) (Logic.Indexed.advance a j) b x y) ∗
        Logic.Indexed.region γ a g t ((xs.set i y).set j x))

Theseus.Logic.Indexed.OrdinaryEval.call2 {p : Program} {m out : Memory} {v x y : Value} {l r : Expr} {name : String}
  {i : Info} (first : Logic.Eval p l m x m) (second : Logic.Eval p r m y m)
  (run :
    ∀ (order : List Nat) (stack vs : Stack) (k : Code),
      gather order stack = ([x, y], vs) →
        Logic.Object.Ordinary k →
          Logic.To p (State.live (Instr.invoke i name order :: k) stack m) (State.live k (v :: vs) out)) :
  Logic.Indexed.OrdinaryEval p (Expr.call i name [l, r]) m v out

Theseus.Logic.Indexed.OrdinaryEval.load {p : Program} {m out : Memory} {v : Value} {e : Expr} {i : Info} {a : Addr}
  {b : Block} {g : Nat} {t : Ty} (eval : Logic.Indexed.OrdinaryEval p e m (Value.loc a) out)
  (h : Logic.Indexed.Slot out a b g t Phase.live v) (readable : v ≠ Value.uninit) :
  Logic.Indexed.OrdinaryEval p (Expr.cast i "LValueToRValue" e) m v out

Theseus.Logic.Indexed.OrdinaryEval.assign {p : Program} {m mid out : Memory} {v x : Value} {l r : Expr} {i : Info}
  {a : Addr} {b : Block} {g : Nat} {t : Ty} (rhs : Logic.Indexed.OrdinaryEval p r m v mid)
  (lhs : Logic.Indexed.OrdinaryEval p l mid (Value.loc a) out) (h : Logic.Indexed.Slot out a b g t Phase.live x) :
  Logic.Indexed.OrdinaryEval p (Expr.binary i "=" l r) m (Value.loc a) (Logic.Indexed.put out a b v)

Theseus.Logic.Indexed.OrdinaryEval.discard {p : Program} {m out : Memory} {v : Value} {e : Expr} {k : Code} {vs : Stack}
  (h : Logic.Indexed.OrdinaryEval p e m v out) (phase : Logic.Object.Ordinary k) :
  Logic.To p (State.live (Instr.exec (Stmt.eval e) :: k) vs m) (State.live k vs out)

Theseus.Library.RefArray.linkNumbers : Header.Linked Library.RefArray.library Library.RefArray.numbers

Theseus.Library.RefArray.linkObjects : Header.Linked Library.RefArray.library Library.RefArray.objects

Theseus.Library.RefArray.trackedObjects : Header.Linked Library.Mini.library Library.RefArray.objects

Theseus.Library.RefArray.witnessNumbers : OutcomeOf Library.RefArray.numbers (Outcome.normal 42)

Theseus.Library.RefArray.witnessObjects : OutcomeOf Library.RefArray.objects (Outcome.normal 20)

Theseus.Library.RefArray.Selection.distinct (a b : Library.RefArray.Selection) (diff : a ≠ b) :
  a.template.exchangeFn ≠ b.template.exchangeFn ∧
    a.template.cls ≠ b.template.cls ∧
      a.template.atFn ≠ b.template.atFn ∧ a.template.sizeFn ≠ b.template.sizeFn ∧ a.template.slotFn ≠ b.template.slotFn

Theseus.Library.RefArray.selected (c : Library.RefArray.Selection) :
  Library.RefArray.Matches Library.RefArray.library c.template c.symbols

Theseus.Library.RefArray.Matches.link {h p : Program} {d : Library.RefArray.Template} {s : Library.RefArray.Symbols}
  (checked : Library.RefArray.Matches h d s) (linked : Header.Linked h p) : Library.RefArray.Matches p d s

Theseus.Library.RefArray.linked {p : Program} (link : Header.Linked Library.RefArray.library p)
  (c : Library.RefArray.Selection) : Library.RefArray.Matches p c.template c.symbols

Theseus.Library.RefArray.reject_mixed_names :
  ¬Library.RefArray.Matches Library.RefArray.library Library.RefArray.Selection.int2.template
      Library.RefArray.Selection.tracked4.symbols

Theseus.Library.RefArray.Number.project {m : Memory} {x : Library.RefArray.Number}
  (h : Library.RefArray.Number.live m x) : Library.RefArray.Projection m x.loc none x.value

Theseus.Library.RefArray.Active.project {q : Library.Mini.Plan} {x : Library.Mini.Item} {m : Memory}
  (h : Library.RefArray.Active q m x) : Library.RefArray.Projection m x.loc (some Library.Mini.valueId) x.value

Theseus.Library.RefArray.Active.preserve {q : Library.Mini.Plan} {x : Library.Mini.Item} {m out : Memory}
  (h : Library.RefArray.Active q m x) (keep : ∀ (j : Nat), x.owns j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) : Library.RefArray.Active q out x

Theseus.Library.RefArray.int_instances (small : Bool) :
  (if small = true then Library.RefArray.Selection.int2 else Library.RefArray.Selection.int4).template.toTypeName =
    Library.RefArray.integers.name

Theseus.Library.RefArray.tracked_instances (q : Library.Mini.Plan) (small : Bool) :
  (if small = true then Library.RefArray.Selection.tracked2
        else Library.RefArray.Selection.tracked4).template.toTypeName =
    (Library.RefArray.objectsOf q).name

Theseus.Library.RefArray.Handles.exchange {α : Type} {m : Memory} {s : Library.RefArray.Site}
  {d : Library.RefArray.Template} {E : Library.RefArray.Element α} {x y : α} {xs : List α}
  (h : Library.RefArray.Handles m d s E (Library.RefArray.ends x xs y)) :
  Library.RefArray.Handles m d s E (Library.RefArray.ends y xs x)

Theseus.Library.RefArray.Handles.project {α : Type} {m : Memory} {s : Library.RefArray.Site}
  {d : Library.RefArray.Template} {i : Nat} {E : Library.RefArray.Element α} {x : α} {xs : List α}
  (h : Library.RefArray.Handles m d s E xs) (atIndex : xs[i]? = some x) :
  Library.RefArray.Projection m (E.loc x) E.via (E.value x)

Theseus.Library.RefArray.Handles.preserve {α : Type} {m out : Memory} {s : Library.RefArray.Site}
  {d : Library.RefArray.Template} {E : Library.RefArray.Element α} {xs : List α}
  (h : Library.RefArray.Handles m d s E xs)
  (keep : ∀ (j : Nat), j < m.blocks.size → ¬s.writes j → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) : Library.RefArray.Handles out d s E xs

Theseus.Library.RefArray.ends_exists {α : Type} {xs : List α} (length : 2 ≤ xs.length) :
  ∃ x mid y, xs = Library.RefArray.ends x mid y

Theseus.Library.RefArray.own.inspect {α : Type} {m : Memory} {s : Library.RefArray.Site} {γ : Iris.GName}
  {E : Library.RefArray.Element α} {xs : List α} :
  Logic.Indexed.heap γ m ∗ Library.RefArray.own γ s E xs ⊢ ⌜Library.RefArray.Snapshot m s E xs⌝

Theseus.Library.RefArray.Endpoints.effect {α : Type} {E : Library.RefArray.Element α} {x y : α} {m : Memory}
  {s : Library.RefArray.Site} {b : Block} {i : Nat} (h : Library.RefArray.Endpoints m s E b i x y) :
  Logic.Indexed.Changes m (Library.RefArray.swapped m s E b i x y) 0 s.writes

Theseus.Library.RefArray.Endpoints.different {α : Type} {E : Library.RefArray.Element α} {x y : α} {m : Memory}
  {s : Library.RefArray.Site} {b : Block} {i : Nat} (h : Library.RefArray.Endpoints m s E b i x y) : s.base ≠ s.addr i

Theseus.Library.RefArray.Snapshot.endpoints {α : Type} {E : Library.RefArray.Element α} {x y : α} {xs : List α}
  {m : Memory} {s : Library.RefArray.Site} (h : Library.RefArray.Snapshot m s E (Library.RefArray.ends x xs y)) :
  ∃ b, Library.RefArray.Endpoints m s E b (xs.length + 1) x y

Theseus.Library.RefArray.own.exchange {α : Type} {E : Library.RefArray.Element α} {x y : α} {xs : List α} {m : Memory}
  {s : Library.RefArray.Site} {b : Block} {γ : Iris.GName}
  (h : Library.RefArray.Endpoints m s E b (xs.length + 1) x y) :
  Logic.Indexed.heap γ m ∗ Library.RefArray.own γ s E (Library.RefArray.ends x xs y) ⊢
    |==>
      (Logic.Indexed.heap γ (Library.RefArray.swapped m s E b (xs.length + 1) x y) ∗
        Library.RefArray.own γ s E (Library.RefArray.ends y xs x))

Theseus.Library.RefArray.Layout.preserve {m out : Memory} {d : Library.RefArray.Template} {s : Library.RefArray.Site}
  {n : Nat} (h : Library.RefArray.Layout m d s) (step : Logic.Indexed.Changes m out n s.writes) :
  Library.RefArray.Layout out d s

Theseus.Library.RefArray.Source.lit_eval {p : Program} {m : Memory} {j : Nat} (pos : String) (bound : j < 2 ^ 31) :
  Logic.Eval p (Library.RefArray.Source.lit pos j) m (Value.num ↑j) m

Theseus.Library.RefArray.size {p : Program} {m : Memory} {s : Library.RefArray.Site} {d : Library.RefArray.Template}
  {δ : Library.RefArray.Symbols} (checked : Library.RefArray.Matches p d δ) (h : Library.RefArray.Layout m d s) :
  Library.RefArray.Returns p m s d.sizeFn [] 1 (Value.num ↑d.capacity)

Theseus.Library.RefArray.slot {p : Program} {m : Memory} {s : Library.RefArray.Site} {d : Library.RefArray.Template}
  {δ : Library.RefArray.Symbols} {j : Nat} (checked : Library.RefArray.Matches p d δ)
  (h : Library.RefArray.Layout m d s) (bound : j < d.capacity) :
  Library.RefArray.Returns p m s d.slotFn [Value.num ↑j] 2 (Value.loc (s.addr j))

Theseus.Library.RefArray.access {p : Program} {m : Memory} {s : Library.RefArray.Site} {d : Library.RefArray.Template}
  {δ : Library.RefArray.Symbols} {α : Type} {E : Library.RefArray.Element α} {xs : List α} {x : α} {j : Nat}
  (checked : Library.RefArray.Matches p d δ) (h : Library.RefArray.Layout m d s)
  (ok : Library.RefArray.Handles m d s E xs) (read : Library.RefArray.Snapshot m s E xs) (atIndex : xs[j]? = some x) :
  Library.RefArray.Returns p m s d.atFn [Value.num ↑j] 2 (Value.loc (E.loc x))

Theseus.Library.RefArray.operations {p : Program} {d : Library.RefArray.Template} {δ : Library.RefArray.Symbols}
  (checked : Library.RefArray.Matches p d δ) : Library.RefArray.Operations p d

Theseus.Library.RefArray.Source.last_eval {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {pos other : String} (lo : 2 ≤ d.capacity) (hi : d.capacity < 2 ^ 31) :
  Logic.Eval p (Library.RefArray.Source.lastIndex d pos other) m (Value.num ↑(d.capacity - 1)) m

Theseus.Library.RefArray.Operations.call {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {pos id : String} {j : Nat} {e : Expr} (ops : Library.RefArray.Operations p d)
  (h : Library.RefArray.Layout m d s) (name : m.lookup id = Except.ok (Value.loc s.loc))
  (idx : Logic.Eval p e m (Value.num ↑j) m) (bound : j < d.capacity) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.Indexed.OrdinaryEval p (Library.RefArray.Source.slotCall d pos id e) m (Value.loc (s.addr j))
    (Library.Method.padded m 2)

Theseus.Library.RefArray.Operations.read {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {pos id : String} {j : Nat} {α : Type} {E : Library.RefArray.Element α} {x : α}
  {b : Block} {e : Expr} (ops : Library.RefArray.Operations p d) (h : Library.RefArray.Layout m d s)
  (name : m.lookup id = Except.ok (Value.loc s.loc)) (idx : Logic.Eval p e m (Value.num ↑j) m) (bound : j < d.capacity)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) (cell : Library.RefArray.Cell m s E b j x) :
  Logic.Indexed.OrdinaryEval p (Library.RefArray.Source.load pos d.ptr (Library.RefArray.Source.slotCall d pos id e)) m
    (E.pointer x) (Library.Method.padded m 2)
```

## Automatic plans and tracked elements

```lean
Theseus.Library.Mini.Fresh.reserve_record (f : Library.Mini.Fresh) (cls : String) (space : f.bs.size + 5 ≤ 2 ^ 31) :
  f.before.reserveLocal (Library.RecordLocal.binding f.id cls) = Except.ok (f.dest (Ty.record cls), f.site.loc)

Theseus.Library.Mini.LocalItem.transport {m out : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {id : String}
  (h : Library.Mini.LocalItem m r x id) (keep : ∀ (j : Nat), x.owns j → Library.Mini.Kept m out j)
  (rt : out.constantFloor = none) : Library.Mini.LocalItem out r x id

Theseus.Library.Mini.LocalPlan.literal_int {j : Info} {n : Int} (int : j.ty = Ty.int) (fits : Logic.Fits n) :
  literal j n = Value.num n

Theseus.Library.Mini.LocalPlan.negative_one {p : Program} {m : Memory} {s t : String} :
  Logic.Eval p (Expr.unary (Library.Mini.Source.info s) "-" false (Expr.lit (Library.Mini.Source.info t) 1)) m
    (Value.num (-1)) m

Theseus.Library.Mini.LocalPlan.beginRecord {f : Library.Mini.Fresh} {p : Program} (nz : f.bs.size ≠ 0)
  (space : f.bs.size + 5 ≤ 2 ^ 31) :
  (f.dest Library.Mini.planTy).beginRecord Library.Mini.Source.planRecord.fields (some Library.Mini.planTy) p.records
      none none false (some f.site.loc) =
    Except.ok (Library.Mini.LocalPlan.stage f 0, Value.loc f.site.loc)

Theseus.Library.Mini.LocalPlan.body {f : Library.Mini.Fresh} {p : Program} (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) :
  Logic.Exec p Library.Mini.Source.planCtor.body (Library.Mini.LocalPlan.frame f 0) (Library.Mini.LocalPlan.frame f 3)

Theseus.Library.Mini.LocalPlan.launch {f : Library.Mini.Fresh} {p : Program} {i : Info} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
  (space : f.bs.size + 5 ≤ 2 ^ 31) (type : i.ty = Library.Mini.planTy) :
  Logic.To p
    (State.live
      (Instr.construct i Library.Mini.Source.planCtorName [] ::
        Instr.initLocal i (Library.RecordLocal.binding f.id Library.Mini.planCls) f.site.loc :: k)
      vs (f.dest Library.Mini.planTy))
    (State.live (Instr.exec Library.Mini.Source.planCtor.body :: Library.Mini.LocalPlan.tail f i k) vs
      (Library.Mini.LocalPlan.frame f 0))

Theseus.Library.Mini.LocalPlan.publish (f : Library.Mini.Fresh) :
  (Library.Method.padded (Library.Mini.LocalPlan.stage f 3) 1).onExit "" (Value.loc f.site.loc) =
    Library.Mini.LocalPlan.after f

Theseus.Library.Mini.LocalPlan.effect {f : Library.Mini.Fresh} (nz : f.bs.size ≠ 0)
  (rt : f.before.constantFloor = none) :
  Library.Mini.PlanAt (Library.Mini.LocalPlan.after f) f.plan Library.Mini.Budget.initial ∧
    Library.Mini.LocalEffect f (Library.Mini.LocalPlan.after f) f.planScope

Theseus.Library.Mini.LocalPlan.construct {f : Library.Mini.Fresh} {p : Program}
  (link : Header.Linked Library.Mini.library p) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
  (space : f.bs.size + 5 ≤ 2 ^ 31) (i : Info) (type : i.ty = Library.Mini.planTy) :
  ∃ out,
    Logic.Exec p (Library.Mini.LocalPlan.stmt f i) f.before out ∧
      Library.Mini.PlanAt out f.plan Library.Mini.Budget.initial ∧ Library.Mini.LocalEffect f out f.planScope

Theseus.Library.Mini.Tracked.Build.direct_entry_at {p : Program} {vs : Stack} {b : Library.Mini.Budget}
  {place : Library.Mini.Tracked.Placement} {g : Library.Mini.Tracked.Build place} (next : Code)
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt g.m g.q b) (room : g.x.root + 5 ≤ 2 ^ 31) :
  enterFunction p Library.Mini.trackedCtorName [Value.ptr g.x.loc, Value.num g.value, Value.loc g.q.loc]
      (Instr.drop :: next) vs g.started =
    Except.ok
      (State.live
        (Instr.exec Library.Mini.Source.trackedCtor.body ::
          Instr.endCall Library.Mini.trackedCtorName Ty.void :: Instr.barrier :: Instr.drop :: next)
        vs (g.frame Library.Mini.Tracked.Origin.direct 0))

Theseus.Library.Mini.LocalTracked.prior {f : Library.Mini.Fresh} {r : Library.Mini.Plan} {b : Library.Mini.Budget}
  (n : Int) (h : Library.Mini.PlanAt f.before r b) :
  Library.Mini.PlanAt (Library.Mini.LocalTracked.build f r n).m (Library.Mini.LocalTracked.build f r n).q b

Theseus.Library.Mini.LocalTracked.beginRecord {f : Library.Mini.Fresh} {p : Program} {r : Library.Mini.Plan} {n : Int}
  (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) (space : f.bs.size + 5 ≤ 2 ^ 31) :
  (f.dest Library.Mini.trackedTy).beginRecord Library.Mini.Source.trackedRecord.fields (some Library.Mini.trackedTy)
      p.records none none false (some f.site.loc) =
    Except.ok ((Library.Mini.LocalTracked.build f r n).started, Value.loc f.site.loc)

Theseus.Library.Mini.LocalTracked.launch {f : Library.Mini.Fresh} {p : Program} {r : Library.Mini.Plan}
  {b : Library.Mini.Budget} {n : Int} {i j l : Info} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt f.before r b)
  (name : f.before.lookup r.id = Except.ok (Value.loc r.loc)) (ne : r.id ≠ f.id) (space : f.bs.size + 5 ≤ 2 ^ 31)
  (type : i.ty = Library.Mini.trackedTy) (int : j.ty = Ty.int) (fits : Logic.Fits n) :
  Logic.To p
    (State.live
      (Instr.eval (Expr.construct i Library.Mini.trackedCtorName [Expr.lit j n, Expr.var l r.id]) ::
        Instr.initLocal i (Library.RecordLocal.binding f.id Library.Mini.trackedCls) f.site.loc :: k)
      vs (f.dest Library.Mini.trackedTy))
    (State.live (Instr.exec Library.Mini.Source.trackedCtor.body :: Library.Mini.LocalTracked.tail f i k) vs
      ((Library.Mini.LocalTracked.build f r n).frame Library.Mini.Tracked.Origin.direct 0))

Theseus.Library.Mini.LocalTracked.publish {f : Library.Mini.Fresh} {r : Library.Mini.Plan} {n : Int}
  (rt : f.before.constantFloor = none) :
  (Library.Mini.LocalTracked.build f r n).complete.onExit Library.Mini.trackedDtorName (Value.loc f.site.loc) =
    Library.Mini.LocalTracked.after f r n

Theseus.Library.Mini.LocalTracked.effect {f : Library.Mini.Fresh} {r : Library.Mini.Plan} {b : Library.Mini.Budget}
  (plan : Library.Mini.PlanAt f.before r b) (n : Int) :
  Library.Mini.LocalItem (Library.Mini.LocalTracked.after f r n) r (f.item n) f.id ∧
    Library.Mini.LocalEffect f (Library.Mini.LocalTracked.after f r n) f.trackedScope

Theseus.Library.Mini.LocalTracked.construct {f : Library.Mini.Fresh} {p : Program} {r : Library.Mini.Plan}
  {b : Library.Mini.Budget} (link : Header.Linked Library.Mini.library p) (plan : Library.Mini.PlanAt f.before r b)
  (name : f.before.lookup r.id = Except.ok (Value.loc r.loc)) (ne : r.id ≠ f.id) (space : f.bs.size + 5 ≤ 2 ^ 31)
  (i j l : Info) (type : i.ty = Library.Mini.trackedTy) (int : j.ty = Ty.int) (n : Int) (fits : Logic.Fits n) :
  ∃ out,
    Logic.Exec p (Library.Mini.LocalTracked.stmt f i j l r n) f.before out ∧
      Library.Mini.LocalItem out r (f.item n) f.id ∧ Library.Mini.LocalEffect f out f.trackedScope

Theseus.Library.Mini.LocalTracked.destroy {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} {k : Code} {vs : Stack} {id : String} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.LocalItem m q x id) (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j)
  (legal : b.Legal) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.destroy Library.Mini.trackedDtorName (Value.loc x.loc) :: k) vs m)
        (State.live k vs out)
        [RollbackTrace.Event.entered { addr := x.loc, generation := 0, dtor := Library.Mini.trackedDtorName }] ∧
      Library.Mini.PlanAt out q b.record ∧
        out.scopes = m.scopes ∧
          out.blocks.size = m.blocks.size + 1 ∧
            out.blocks[m.blocks.size]? = some none ∧
              (∀ (j : Nat), x.owns j → out.blocks[j]? = some none) ∧
                ∀ (j : Nat), j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Tracked.destroy_record {p : Program} {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} {k : Code} {vs : Stack} {hdr : Block} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Tracked.Members m q x) (d : Library.Method.Direct m x.loc hdr Library.Mini.trackedCls)
  (live : hdr.phase = Phase.live) (ok : hdr.owedAt = none) (shape : Library.TwoFields.Shape hdr x.root "d5" "d6" 0 8)
  (plan : Library.Mini.PlanAt m q b) (apart : ∀ (j : Nat), x.owns j → ¬q.owns j) (legal : b.Legal)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.destroy Library.Mini.trackedDtorName (Value.loc x.loc) :: k) vs m)
    (State.live k vs (Library.TwoFields.erase (Library.Mini.Tracked.done m q b x hdr) x.root))
    [RollbackTrace.Event.entered { addr := x.loc, generation := hdr.generation, dtor := Library.Mini.trackedDtorName }]

Theseus.Library.Mini.Tracked.disposal {m : Memory} {q : Library.Mini.Plan} {b : Library.Mini.Budget}
  {x : Library.Mini.Item} (h : Library.Mini.Tracked.Members m q x) (plan : Library.Mini.PlanAt m q b)
  (apart : ∀ (j : Nat), x.owns j → ¬q.owns j) (hdr : Block) :
  have out := Library.TwoFields.erase (Library.Mini.Tracked.done m q b x hdr) x.root;
  Library.Mini.PlanAt out q b.record ∧
    out.scopes = m.scopes ∧
      out.blocks.size = m.blocks.size + 1 ∧
        out.blocks[m.blocks.size]? = some none ∧
          (∀ (j : Nat), x.owns j → out.blocks[j]? = some none) ∧
            ∀ (j : Nat), j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?
```

## Copy growth and caller-visible rollback

```lean
Theseus.Library.Mini.Copy.Frame.unwindFrom {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {j : Nat} {b : Library.Mini.Budget} {k rest : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Copy.Frame m s q t u j b)
  (room : m.blocks.size + 1 + 2 * u.size + 2 ≤ 2 ^ 31)
  (next : nextUnwind (Library.Catch.object m.blocks.size) k = UnwindTarget.cleanup [Instr.leave] rest)
  (scope : Library.Mini.Copy.ScopeOf m t j) (code : Int) :
  have ex := Library.Catch.object m.blocks.size;
  ∃ out,
    Logic.Segment p (State.live (Instr.propagate ex :: k) vs (Library.Mini.Copy.raised m code))
        (State.live (Instr.expire :: Instr.propagate ex :: rest) vs out) (t.entry :: Library.Mini.releases u.items) ∧
      Library.Mini.Copy.Dropped m out s q t u j b code

Theseus.Library.Mini.Grow.temp_plan {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {b : Library.Mini.Budget} {q : Library.Mini.State} (h : Library.Mini.PlanAt m q.plan b) :
  Library.Mini.PlanAt (Library.Mini.Grow.temp m s q n last).f.before q.plan b

Theseus.Library.Mini.Grow.args {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  (h : Library.Mini.Ready m s q) (n : Nat) (last : Addr) :
  have g := Library.Mini.Grow.temp m s q n last;
  Logic.Eval p
      (Library.Mini.Source.deref "66:20" Library.Mini.planTy
        (Library.Mini.Source.load "66:21" Library.Mini.Source.plan))
      g.f.destination (Value.loc q.plan.loc) g.f.destination ∧
    Logic.Eval p (Library.Mini.Source.readVar "66:27" "d17") g.f.destination (Value.num ↑n) g.f.destination

Theseus.Library.Mini.Grow.init_index {b : Library.Mini.Budget} {p : Program} {g : Library.Mini.Growth}
  (h : Library.Mini.PlanAt g.f.before g.r b) (room : g.f.bs.size + 10 ≤ 2 ^ 31) :
  Logic.Exec p Library.Mini.Source.growIndex (g.result b) (Library.Mini.Grow.prepared g b)

Theseus.Library.Mini.Grow.prepare {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr} {b : Library.Mini.Budget}
  {q : Library.Mini.State} {p : Program} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b) (room : m.blocks.size + 13 ≤ 2 ^ 31)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (le : n ≤ Library.Mini.limit) (ordinary : Logic.Object.Ordinary k) :
  Logic.To p
    (State.live (Instr.exec Library.Mini.Source.growTemp :: Instr.exec Library.Mini.Source.growIndex :: k) vs
      (Library.Mini.Grow.frame m s n last).enter)
    (State.live k vs (Library.Mini.Grow.prepared (Library.Mini.Grow.temp m s q n last) b))

Theseus.Library.Mini.Grow.prepare_slot {b : Library.Mini.Budget} {g : Library.Mini.Growth}
  (h : Library.Mini.PlanAt g.f.before g.r b) :
  Logic.Indexed.Slot (Library.Mini.Grow.prepared g b) { block := g.f.bs.size + 9 } (Library.Mini.Copy.index 0) 0 Ty.int
    Phase.live (Value.num 0)

Theseus.Library.Mini.Grow.prepare_tmp {b : Library.Mini.Budget} {g : Library.Mini.Growth}
  (h : Library.Mini.PlanAt g.f.before g.r b) (pos : 0 < g.cap) (le : g.cap ≤ Library.Mini.limit) :
  Library.Mini.Ready (Library.Mini.Grow.prepared g b) g.f.site g.state

Theseus.Library.Mini.Grow.prepare_old {s : Library.Mini.Site} {b : Library.Mini.Budget} {q : Library.Mini.State}
  {g : Library.Mini.Growth} (h : Library.Mini.Ready g.f.before s q) (plan : Library.Mini.PlanAt g.f.before g.r b)
  (eq : g.r = q.plan) : Library.Mini.Ready (Library.Mini.Grow.prepared g b) s q

Theseus.Library.Mini.Grow.prepare_receiver {m : Memory} {s : Library.Mini.Site} {b : Library.Mini.Budget}
  {q : Library.Mini.State} (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b) (n : Nat)
  (last : Addr) :
  have g := Library.Mini.Grow.temp m s q n last;
  ∃ a,
    (Library.Mini.Grow.prepared g b).lookup "this" = Except.ok (Value.loc { block := a }) ∧
      a ≠ 0 ∧
        ¬q.touches s a ∧
          ¬Library.Mini.Copy.writes g.f.site g.state (g.f.bs.size + 9) a ∧
            (Library.Mini.Grow.prepared g b).blocks[a]? = some (some (Library.Method.self Library.Mini.cls s.loc))

Theseus.Library.Mini.Grow.seed {m : Memory} {s : Library.Mini.Site} {n : Nat} {b : Library.Mini.Budget}
  {q : Library.Mini.State} (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (pos : 0 < n) (le : n ≤ Library.Mini.limit) (space : q.size ≤ n) (last : Addr) :
  have g := Library.Mini.Grow.temp m s q n last;
  Library.Mini.Copy.Frame (Library.Mini.Grow.prepared g b) s q g.f.site g.state (g.f.bs.size + 9)
    (b.spend Library.Mini.Charge.allocation)

Theseus.Library.Mini.Grow.no_table {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {b : Library.Mini.Budget} {q : Library.Mini.State} {p : Program} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (budget : Library.Mini.PlanAt m q.plan b) (zero : b.allocations = 0)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr last], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 12 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.growName order :: k) stack m)
    (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 11)) :: k) vs
      (Library.Mini.Grow.refused m s q n last))

Theseus.Library.Mini.Grow.refused_post {m : Memory} {s : Library.Mini.Site} {b : Library.Mini.Budget}
  {q : Library.Mini.State} (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b) (n : Nat)
  (last : Addr) :
  have out := Library.Mini.Grow.refused m s q n last;
  out.scopes = m.scopes ∧
    out.blocks.size = m.blocks.size + 12 ∧
      out.blocks[m.blocks.size + 11]? = some (some (Library.Dynamic.Rollback.errorBlock 71)) ∧
        (∀ (j : Nat), m.blocks.size ≤ j → j < m.blocks.size + 11 → out.blocks[j]? = some none) ∧
          (∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) ∧
            Library.Mini.Ready out s q ∧ Library.Mini.PlanAt out q.plan b

Theseus.Library.Mini.Grow.copy_prefix {m : Memory} {s : Library.Mini.Site} {n : Nat} {last : Addr}
  {b : Library.Mini.Budget} {q : Library.Mini.State} {p : Program} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (budget : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (ok : b.allocations ≠ 0) (pos : 0 < n)
  (le : n ≤ Library.Mini.limit) (space : q.size ≤ n)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr last], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 7 * q.size + 14 ≤ 2 ^ 31) :
  have g := Library.Mini.Grow.temp m s q n last;
  Library.Mini.Copy.Run p (State.live (Instr.invoke i Library.Mini.growName order :: k) stack m)
    (Library.Mini.Grow.prepared g b) s q g.f.site g.state (g.f.bs.size + 9) (b.spend Library.Mini.Charge.allocation)
    (Library.Mini.Grow.tail k) vs

Theseus.Library.Mini.Grow.Frontier.of_progress {m : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {g : Library.Mini.Growth} {a d : Nat} {b c : Library.Mini.Budget} (h : Library.Mini.PlanAt g.f.before g.r b)
  (pos : 0 < g.cap)
  (step :
    Library.Mini.Copy.Progress (Library.Mini.Grow.prepared g b) m s q g.f.site g.state v (Library.Mini.Grow.idx g) c a
      d)
  (shared : q.plan = g.r) : Library.Mini.Grow.Frontier g m v d

Theseus.Library.Mini.Grow.Frontier.apart {m : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {g : Library.Mini.Growth} {d : Nat} (a : Library.Mini.Grow.Frontier g m v d) (h : Library.Mini.Ready g.f.before s q)
  (j : Nat) : q.owns s j → ¬v.owns g.f.site j

Theseus.Library.Mini.Grow.Frontier.older {m out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {j d n : Nat} {last : Addr} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) out v d)
  (h : Library.Mini.Ready m s q) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size + 3) :
  out.blocks[j]? = (Library.Mini.Grow.frame m s n last).blocks[j]?

Theseus.Library.Mini.Grow.Frontier.original {m out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {j d n : Nat} {last : Addr} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) out v d)
  (lt : j < m.blocks.size) (no : ¬q.plan.owns j) : out.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Grow.Frontier.expire {mid out : Memory} {v : Library.Mini.State} {g : Library.Mini.Growth}
  {p : Program} {k : Code} {vs : Stack} {d : Nat} (a : Library.Mini.Grow.Frontier g mid v d) (empty : g.f.sc = { })
  (scopes : out.scopes = mid.scopes) (dead : out.blocks[Library.Mini.Grow.idx g]? = some none)
  (gone : out.blocks[g.f.site.root]? = some none) :
  Logic.To p (State.live (Instr.expire :: k) vs out) (State.live k vs (Library.Mini.Grow.afterScope g out))

Theseus.Library.Mini.Grow.Dropped.holes {mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {g : Library.Mini.Growth} {j d : Nat} {b : Library.Mini.Budget} {code : Int}
  (gone : Library.Mini.Grow.Dropped g mid out s q v b code) (a : Library.Mini.Grow.Frontier g mid v d)
  (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (ne : mid.blocks.size ≠ j) : out.blocks[j]? = some none

Theseus.Library.Mini.Grow.Dropped.exit {m mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {p : Program} {k : Code} {vs : Stack} {n d : Nat} {last : Addr} {b : Library.Mini.Budget} {code : Int}
  (gone : Library.Mini.Grow.Dropped (Library.Mini.Grow.temp m s q n last) mid out s q v b code)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v d) (h : Library.Mini.Ready m s q) :
  have ex := Library.Catch.object mid.blocks.size;
  Logic.To p
    (State.live (Instr.expire :: Instr.propagate ex :: Instr.endCall Library.Mini.growName Ty.void :: k) vs out)
    (State.live (Instr.propagate ex :: k) vs
      (Library.Mini.Grow.close m (Library.Mini.Grow.afterScope (Library.Mini.Grow.temp m s q n last) out)))

Theseus.Library.Mini.Grow.refused_rollback {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b) (n : Nat)
  (last : Addr) :
  Library.Mini.Grow.RolledBack m (Library.Mini.Grow.refused m s q n last) q.plan 12 (m.blocks.size + 11) 71 ∧
    Library.Mini.Ready (Library.Mini.Grow.refused m s q n last) s q ∧
      Library.Mini.PlanAt (Library.Mini.Grow.refused m s q n last) q.plan b

Theseus.Library.Mini.Grow.Dropped.rollback {m mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {n d : Nat} {last : Addr} {b : Library.Mini.Budget} {code : Int}
  (gone : Library.Mini.Grow.Dropped (Library.Mini.Grow.temp m s q n last) mid out s q v b code)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v d) (h : Library.Mini.Ready m s q) :
  have final := Library.Mini.Grow.close m (Library.Mini.Grow.afterScope (Library.Mini.Grow.temp m s q n last) out);
  Library.Mini.Grow.RolledBack m final q.plan (16 + 9 * v.size + d) mid.blocks.size code ∧
    Library.Mini.Ready final s q ∧ Library.Mini.PlanAt final q.plan (Library.Mini.counted b v.items)

Theseus.Library.Mini.Grow.unwind {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State} {p : Program}
  {k rest : Code} {vs : Stack} {n d : Nat} {last : Addr} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v d)
  (f :
    Library.Mini.Copy.Frame mid s q (Library.Mini.Grow.temp m s q n last).f.site v
      (Library.Mini.Grow.idx (Library.Mini.Grow.temp m s q n last)) b)
  (room : mid.blocks.size + 1 + 2 * v.size + 2 ≤ 2 ^ 31)
  (target :
    nextUnwind (Library.Catch.object mid.blocks.size) rest =
      UnwindTarget.cleanup [Instr.leave] (Instr.endCall Library.Mini.growName Ty.void :: k))
  (code : Int) :
  have ex := Library.Catch.object mid.blocks.size;
  have events := (Library.Mini.Grow.temp m s q n last).f.site.entry :: Library.Mini.releases v.items;
  ∃ out,
    Logic.Segment p (State.live (Instr.propagate ex :: rest) vs (Library.Mini.Copy.raised mid code))
        (State.live (Instr.propagate ex :: k) vs out) events ∧
      Library.Mini.Grow.RolledBack m out q.plan (16 + 9 * v.size + d) mid.blocks.size code ∧
        Library.Mini.Ready out s q ∧
          Library.Mini.PlanAt out q.plan (Library.Mini.counted b v.items) ∧
            events.Nodup ∧
              ∀ (j : Nat), v.owns (Library.Mini.Grow.temp m s q n last).f.site j → out.blocks[j]? = some none

Theseus.Library.Mini.Grow.fail {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State} {p : Program}
  {k rest : Code} {vs : Stack} {n d count : Nat} {last : Addr} {b c paid : Library.Mini.Budget} {code : Int}
  {start : State} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v d)
  (f :
    Library.Mini.Copy.Frame mid s q (Library.Mini.Grow.temp m s q n last).f.site v
      (Library.Mini.Grow.idx (Library.Mini.Grow.temp m s q n last)) c)
  (charged : Library.Mini.Copy.Passed (b.spend Library.Mini.Charge.allocation) v.size paid)
  (stop : Library.Mini.Copy.Refused paid d code c) (strict : v.size < count)
  (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31)
  (target :
    nextUnwind (Library.Catch.object mid.blocks.size) rest =
      UnwindTarget.cleanup [Instr.leave] (Instr.endCall Library.Mini.growName Ty.void :: k))
  (run :
    Logic.To p start
      (State.live (Instr.propagate (Library.Catch.object mid.blocks.size) :: rest) vs
        (Library.Mini.Copy.raised mid code))) :
  Library.Mini.Grow.Failure p start m s q b k vs count

Theseus.Library.Mini.Grow.attempt {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program} {k : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} {n : Nat} {last : Addr} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (pos : 0 < n) (le : n ≤ Library.Mini.limit) (space : q.size ≤ n)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr last], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31) :
  have initial := State.live (Instr.invoke i Library.Mini.growName order :: k) stack m;
  Library.Mini.Grow.Prefix p initial m s q n last b k vs ∨ Library.Mini.Grow.Failure p initial m s q b k vs q.size

Theseus.Library.Mini.Grow.Completed.invalidates {m out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {cost i : Nat} {x : Library.Mini.Item} (step : Library.Mini.Grow.Completed m out s q v cost) (borrow : q.Borrow i x)
  (j : Nat) : ¬v.Borrow j x
```

## Returned iterators, materialization and exit

```lean
Theseus.Logic.Arguments.ctor2_first {p : Program} {t : State} {k : Code} {vs : Stack} {m out : Memory} {i : Info}
  {x y : Value} {a b : Expr} {fn : String}
  (first :
    ∀ {tail : Code} {vs : List Value},
      (∀ (mem : Memory) (v : Value), dispatchPhase mem v tail = dispatchPhase mem v k) →
        Logic.To p (State.live (Instr.eval a :: tail) vs m) (State.live tail (x :: vs) out))
  (second : Logic.Eval p b m y m) (second' : Logic.Eval p b out y out)
  (call :
    ∀ (order : List Nat) (stack : Stack),
      gather order stack = ([x, y], vs) → Logic.To p (State.live (Instr.construct i fn order :: k) stack out) t) :
  Logic.To p (State.live (Instr.eval (Expr.construct i fn [a, b]) :: k) vs m) t

Theseus.Library.Ring.Source.endpoint_def {p : Program} (link : Header.Linked Library.Ring.library p)
  (dest : Library.Ring.Destination) :
  List.find? (fun x => x.name == dest.name) p.funcs =
    some (Library.Ring.Source.observer dest.name (Ty.record Library.Ring.iteratorName) dest.result)

Theseus.Library.Ring.Source.iterator_def {p : Program} (link : Header.Linked Library.Ring.library p) :
  List.find? (fun x => x.name == Library.Ring.iteratorName) p.records = some Library.Ring.Source.iteratorRecord

Theseus.Library.Ring.Source.iterator_ctor_def {p : Program} (link : Header.Linked Library.Ring.library p) :
  List.find? (fun x => x.name == Library.Ring.Source.iteratorCtorName) p.funcs = some Library.Ring.Source.iteratorCtor

Theseus.Library.Ring.Source.iterator_shape {p : Program} (link : Header.Linked Library.Ring.library p) :
  Memory.layout p.records (p.records.length + 1) Library.Ring.Source.iteratorRecord.fields =
    Except.ok { size := 16, alignment := 8, slots := [(0, 8), (8, 8)] }

Theseus.Library.Ring.IteratorResult.reserve {f : Library.Ring.IteratorResult} {a : Addr} {p : Program}
  (link : Header.Linked Library.Ring.library p) (nz : Array.size f.bs ≠ 0) (budget : f.limit) :
  (f.claimed a).beginRecord Library.Ring.Source.iteratorRecord.fields (some (Ty.record Library.Ring.iteratorName))
      p.records none none false f.slot =
    Except.ok (f.started a, Value.loc f.site.loc)

Theseus.Library.Ring.IteratorResult.stage_root {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat}
  (nz : Array.size f.bs ≠ 0) (index parent : Bool) :
  (f.stage a j index parent).element f.site.loc = Except.ok (f.rootBlock Phase.constructing)

Theseus.Library.Ring.IteratorResult.ctor_body {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat} {p : Program}
  (nz : Array.size f.bs ≠ 0) (runtime : f.before.constantFloor = none) :
  Logic.Exec p Library.Ring.Source.iteratorCtorBody (f.stage a j false false) (f.stage a j true true)

Theseus.Library.Ring.IteratorResult.ctor_enter {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat} {p : Program}
  {k : Code} {vs : Stack} (link : Header.Linked Library.Ring.library p) (nz : Array.size f.bs ≠ 0)
  (runtime : f.before.constantFloor = none) (budget : f.limit) :
  enterFunction p Library.Ring.Source.iteratorCtorName [Value.ptr f.site.loc, Value.num ↑j, Value.ptr a] k vs
      (f.started a) =
    Except.ok
      (State.live
        (Instr.exec Library.Ring.Source.iteratorCtorBody ::
          Instr.endCall Library.Ring.Source.iteratorCtorName Ty.void :: Instr.barrier :: k)
        vs (f.stage a j false false))

Theseus.Library.Ring.IteratorResult.launch {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat} {p : Program}
  {k : Code} {vs : Stack} (link : Header.Linked Library.Ring.library p) (nz : Array.size f.bs ≠ 0)
  (runtime : f.before.constantFloor = none) (budget : f.limit) (i : Info) (order : List Nat) (args : Stack)
  (hd : gather order args = ([Value.num ↑j, Value.ptr a], vs)) :
  launchCtor p f.dest.info Library.Ring.Source.iteratorCtorName order (f.tail i k) args (f.arguments a) false =
    State.live (Instr.exec Library.Ring.Source.iteratorCtorBody :: f.continuation i k) vs (f.stage a j false false)

Theseus.Library.Ring.IteratorResult.after_constructed (f : Library.Ring.IteratorResult) (a : Addr) (j : Nat) :
  f.Constructed (f.after a j)

Theseus.Library.Ring.IteratorResult.publish (f : Library.Ring.IteratorResult) (a : Addr) (j : Nat) :
  (f.completed a j).onExit "" (Value.loc f.site.loc) = f.current a j (f.attach { } :: f.outer)

Theseus.Library.Ring.IteratorResult.promote {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat} {p : Program}
  {k : Code} {vs : Stack} {i : Info} (nz : Array.size f.bs ≠ 0) (outer : Scope) (tail : List Scope) (inner : Scope)
  (kind : inner = { } ∨ inner = f.params) :
  have before := f.current a j (f.attach inner :: outer :: tail);
  have out := f.current a j (inner :: f.attach outer :: tail);
  Logic.To p (State.live (Instr.promote i :: k) (Value.loc f.site.loc :: vs) before)
    (State.live k (Value.loc f.site.loc :: vs) out)

Theseus.Library.Ring.IteratorResult.return_result {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat} {p : Program}
  {k : Code} {vs : Stack} {i : Info} (nz : Array.size f.bs ≠ 0) :
  Logic.To p
    (State.live (Library.Ring.IteratorResult.promoteCode i k) (Value.loc f.site.loc :: vs)
      (f.current a j (f.attach { } :: f.outer)))
    (State.live k (Value.loc f.site.loc :: vs) (f.after a j))

Theseus.Library.Ring.IteratorResult.endpoint {f : Library.Ring.IteratorResult} {p : Program} {b : Block}
  {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Readable s f.before q b)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (phase : Logic.Object.Ordinary k) (budget : f.limit)
  (dest : Info) :
  Logic.To p (State.live (Instr.invoke i f.dest.name order :: f.destination dest k) stack f.initial)
    (State.live (f.destination dest k) (Value.loc f.site.loc :: vs)
      (f.after s.loc (Library.Ring.Destination.index q.count f.dest)))

Theseus.Library.Ring.IteratorResult.cursor {f : Library.Ring.IteratorResult} {a : Addr} {j : Nat}
  (nz : Array.size f.bs ≠ 0) (runtime : f.before.constantFloor = none) :
  Library.Ring.Cursor f.site (f.after a j) a j (f.rootBlock Phase.live) (f.indexAt j true)

Theseus.Library.Ring.IteratorResult.Held.live {f : Library.Ring.IteratorResult} {m : Memory} (h : f.Held m)
  (rt : m.constantFloor = none) : Library.Ring.Positioned f.site m

Theseus.Library.Ring.IteratorResult.Held.changed {f : Library.Ring.IteratorResult} {m out : Memory} {d : Nat}
  {W : Nat → Prop} (h : f.Held m) (step : Logic.Indexed.Changes m out d W) : f.Held out

Theseus.Library.Ring.IteratorResult.destroy {f : Library.Ring.IteratorResult} {m : Memory} {p : Program} {k : Code}
  {vs : Stack} (h : f.Held m) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc f.site.loc) :: k) vs m) (State.live k vs out) ∧
      f.Destroyed m out

Theseus.Library.Ring.IteratorResult.issue {f : Library.Ring.IteratorResult} {out : Memory} {a : Addr} {j : Nat}
  {γ : Iris.GName} (nz : Array.size f.bs ≠ 0) (runtime : f.before.constantFloor = none)
  (same : out.blocks = (f.after a j).blocks) (rt : out.constantFloor = none) :
  Logic.Indexed.heap γ f.before ⊢ |==> (Logic.Indexed.heap γ out ∗ Library.Ring.position f.site γ a j ∗ f.storage γ)

Theseus.Library.Ring.IteratorResult.release_tickets {f : Library.Ring.IteratorResult} {m out : Memory} {a : Addr}
  {j : Nat} {γ : Iris.GName} (h : f.Held m) (d : f.Destroyed m out) (rt : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.Ring.position f.site γ a j ∗ f.storage γ ⊢ |==> Logic.Indexed.heap γ out

Theseus.Library.Ring.IteratorResult.retire_spec {p : Program} :
  Library.Ring.RetireIterator p Library.Ring.iterator Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.IteratorResult.temporary_eval {f : Library.Ring.IteratorResult} {p : Program}
  {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {b : Block} {k : Code} {vs : Stack} {loc : String}
  {receiver : Expr} (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Readable s f.before q b)
  (tmp : ∀ (id : String), f.dest ≠ Library.Ring.Destination.named id)
  (arg : Logic.Eval p receiver f.before.enter (Value.ptr s.loc) f.before.enter) (phase : Logic.Object.Ordinary k)
  (budget : f.limit) :
  Logic.To p
    (State.live (Instr.eval (Library.Ring.IteratorResult.temporary f.dest loc receiver) :: k) vs f.before.enter)
    (State.live k (Value.loc f.site.loc :: vs) (f.after s.loc (Library.Ring.Destination.index q.count f.dest)))

Theseus.Library.Ring.IteratorResult.acquire {f : Library.Ring.IteratorResult} {p : Program} {s : Library.Ring.Site}
  {q : Library.Circular.Buffer Int} {k : Code} {vs : Stack} {n : Nat} {γ : Iris.GName} {xs : List Int} {state : State}
  {out : Memory} {shape : Memory → Prop} {result : Logic.Exit} (live : Library.Ring.Live s n f.before)
  (rep : Library.Circular.Represents q n xs) (path : Logic.To p state (Logic.resume k vs result out))
  (same : out.blocks = (f.after s.loc (Library.Ring.Destination.index q.count f.dest)).blocks)
  (rt : out.constantFloor = none) (post : shape out) :
  Logic.Indexed.Rule γ p state f.before (Library.Ring.ownBuffer s γ q) k vs
    (f.acquired Library.Ring.iterator Library.Ring.IteratorResult.lifetime Library.Ring.concrete s n γ xs result shape)

Theseus.Library.Ring.IteratorResult.temporary_spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.MakeTemporary p Library.Ring.concrete Library.Ring.iterator Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.IteratorResult.local_reserve {id : String} {bs : Logic.Object.StorageMap} {sc : Scope}
  {rest : List Scope} (budget : Array.size bs + 7 ≤ 2 ^ 31) :
  have f := Library.Ring.IteratorResult.named bs sc rest id;
  f.before.enter.reserveLocal (Library.Ring.Destination.binding id) = Except.ok (f.initial, f.site.loc)

Theseus.Library.Ring.IteratorResult.named_eval {p : Program} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {b : Block} {k : Code} {vs : Stack} {loc obj id : String} {bs : Logic.Object.StorageMap} {sc : Scope}
  {rest : List Scope} (link : Header.Linked Library.Ring.library p)
  (r : Library.Ring.Readable s (Library.Ring.IteratorResult.named bs sc rest id).before q b)
  (name : (Library.Ring.IteratorResult.named bs sc rest id).before.lookup obj = Except.ok (Value.loc s.loc))
  (ne : obj ≠ id) (phase : Logic.Object.Ordinary k) (budget : Array.size bs + 7 ≤ 2 ^ 31) :
  have f := Library.Ring.IteratorResult.named bs sc rest id;
  Logic.To p (State.live (Instr.exec (Library.Ring.IteratorResult.declaration id loc obj) :: k) vs f.before)
    (State.live k vs (f.installed s.loc id sc rest))

Theseus.Library.Ring.IteratorResult.named_spec {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.MakeNamed p Library.Ring.concrete Library.Ring.iterator Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.IteratorResult.iterators {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Iterators p Library.Ring.concrete Library.Ring.iterator Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.IteratorLifetime.changed {I : Library.Ring.IteratorView} {A : Library.Ring.IteratorLifetime I}
  {f : Library.Ring.IteratorResult} {m out : Memory} {d : Nat} {W : Nat → Prop} (h : A.held f m)
  (step : Logic.Indexed.Changes m out d W) : A.held f out

Theseus.Library.Ring.Client.traversalWeighted :
  List.drop 5 (Library.Ring.Client.body Library.Ring.weighted) =
    Library.Ring.Client.traversal Library.Ring.Client.weightedFile ::
      List.drop 6 (Library.Ring.Client.body Library.Ring.weighted)

Theseus.Library.Ring.Client.weighted_end_qualified :
  Library.Ring.IteratorResult.temporary (Library.Ring.Destination.past true)
      (Library.Ring.Client.loc Library.Ring.Client.weightedFile 9 41)
      (Library.Ring.Client.self (Library.Ring.Client.loc Library.Ring.Client.weightedFile 9 41) "d17" false) ≠
    Library.Ring.IteratorResult.temporary (Library.Ring.Destination.past false)
      (Library.Ring.Client.loc Library.Ring.Client.weightedFile 9 41)
      (Library.Ring.Client.self (Library.Ring.Client.loc Library.Ring.Client.weightedFile 9 41) "d17" false)
```

## Pointer arrays and generic endpoint exchange

```lean
Theseus.Library.PointerLocal.delayed_init {m : Memory} {id : String} {t : Ty} {a : Addr} {n : Nat}
  (nz : m.blocks.size ≠ 0) :
  (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t)) n).initScalar
      (Library.PointerLocal.addr m) (Value.ptr a) =
    Except.ok (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)) n)

Theseus.Library.PointerLocal.delayed_finish {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i : Info}
  {n : Nat} {k : Code} {vs : Stack} (nz : m.blocks.size ≠ 0) :
  Logic.To p
    (State.live (Instr.initLocal i { id := id, ty := t.ptr } (Library.PointerLocal.addr m) :: k) (Value.ptr a :: vs)
      (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t)) n))
    (State.live k vs (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)) n))

Theseus.Library.PointerLocal.delayed_declare {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i : Info}
  {e : Expr} {n : Nat} {k : Code} {vs : Stack} {cast : String} (room : m.blocks.size < 2 ^ 31) (nz : m.blocks.size ≠ 0)
  (read :
    Logic.Indexed.OrdinaryEval p (Expr.cast i cast e)
      (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t)) (Value.ptr a)
      (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.reserved id t)) n))
  (phase : Logic.Object.Ordinary k) :
  Logic.To p
    (State.live (Instr.exec (Stmt.seq [Stmt.decl { id := id, ty := t.ptr } (Expr.cast i cast e)]) :: k) vs m.enter)
    (State.live k vs (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)) n))

Theseus.Library.PointerLocal.delayed_read {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {i j : Info}
  {n : Nat} (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) :
  have mem := Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)) n;
  Logic.Eval p (Expr.cast i "LValueToRValue" (Expr.var j id)) mem (Value.ptr a) mem

Theseus.Library.PointerLocal.delayed_leave {p : Program} {m : Memory} {id : String} {t : Ty} {a : Addr} {n : Nat}
  {k : Code} {vs : Stack} :
  Logic.To p
    (State.live (Instr.leave :: k) vs
      (Library.Method.padded (Library.PointerLocal.place m id (Library.PointerLocal.filled id t a)) n))
    (State.live k vs (Library.Method.padded m (n + 1)))

Theseus.Library.PointerAggregate.Frame.prepare {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {p : Program} (layout : Library.PointerAggregate.Layout d)
  (nz : f.bs.size ≠ 0) (room : f.bs.size + 2 ≤ 2 ^ 31) :
  (f.site d).destination.beginRecord d.record.fields (some d.ty) p.records none none false (some (f.site d).loc) =
    Except.ok (f.started d, Value.loc (f.site d).loc)

Theseus.Library.PointerAggregate.Frame.write {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {a : Addr} (nz : f.bs.size ≠ 0) :
  (f.started d).initField (Value.loc (f.site d).loc) { id := d.fieldName, ty := d.ptr } (Value.ptr a) =
    Except.ok (f.initialized d a)

Theseus.Library.PointerAggregate.Frame.publish {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {a : Addr} :
  (f.initialized d a).onExit "" (Value.loc (f.site d).loc) = f.after d a

Theseus.Library.PointerAggregate.Frame.declare {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {p : Program} {i h : Info} {a : Addr} {e : Expr} {tag : String}
  (record : List.find? (fun x => x.name == d.cls) p.records = some d.record)
  (layout : Library.PointerAggregate.Layout d) (nz : f.bs.size ≠ 0) (room : f.bs.size + 2 ≤ 2 ^ 31) (ty : i.ty = d.ty)
  (arg : Logic.Eval p (Expr.cast h tag e) (f.started d) (Value.ptr a) (f.started d)) :
  Logic.Exec p
    (Stmt.seq [Stmt.decl { id := f.id, ty := d.ty } (Expr.aggregate i AggregateForm.braces [Expr.cast h tag e])])
    (f.site d).before (f.after d a)

Theseus.Library.PointerAggregate.Frame.header {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {a : Addr} {scopes : List Scope} {count : Nat} :
  (f.beforeDrop d a count scopes).blocks[f.bs.size]? = some (some ((f.shape d).header Phase.live))

Theseus.Library.PointerAggregate.Frame.pointer {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {a : Addr} {scopes : List Scope} {count : Nat} :
  (f.beforeDrop d a count scopes).blocks[f.bs.size + 1]? = some (some (f.ptrValue d a))

Theseus.Library.PointerAggregate.Frame.cleanup {f : Library.PointerAggregate.Frame}
  {d : Library.PointerAggregate.Template} {a : Addr} {scopes : List Scope} {count : Nat} {p : Program} {k : Code}
  {vs : Stack} (nz : f.bs.size ≠ 0) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc (f.site d).loc) :: k) vs (f.beforeDrop d a count scopes))
    (State.live k vs { blocks := Logic.Object.holes f.bs (count + 2), scopes := scopes })

Theseus.Library.ScalarExit.destroy_typed {p : Program} {j : Nat} {b : Block} {m : Memory} {k : Code} {vs : Stack}
  {t : Ty} (scalar : Memory.scalarElement t = true) (simple : Library.ScalarExit.SimpleAs b t) (nz : j ≠ 0)
  (present : m.blocks[j]? = some (some b)) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc { block := j }) :: k) vs m)
    (State.live k vs (Library.Dynamic.released m j))

Theseus.Logic.Indexed.Automatic.Pointers.store {s : Logic.Indexed.Automatic.Site} {x : Addr}
  {cells : Logic.Indexed.Automatic.Map} {j n : Nat} {t : Ty} (nz : s.blocks.size ≠ 0) (lt : j < n) :
  (s.install (Logic.Indexed.Automatic.Site.building n j cells t.ptr)).initItem { block := s.blocks.size, index := j }
      (Value.ptr x) =
    Except.ok
      (s.install (Logic.Indexed.Automatic.Site.building n (j + 1) (Std.TreeMap.insert cells j (Value.ptr x)) t.ptr))

Theseus.Logic.Indexed.Automatic.Pointers.finish {s : Logic.Indexed.Automatic.Site} {cells : Logic.Indexed.Automatic.Map}
  {n : Nat} {t : Ty} (nz : s.blocks.size ≠ 0) :
  (s.install (Logic.Indexed.Automatic.Site.building n n cells t.ptr)).fillScalarTail s.addr n (Value.ptr Addr.null) =
    Except.ok (s.install (Logic.Indexed.Automatic.Pointers.active t n cells))

Theseus.Logic.Indexed.Automatic.Pointers.items {s : Logic.Indexed.Automatic.Site} {xs : List Addr} {es : List Expr}
  {p : Program} {cells : Logic.Indexed.Automatic.Map} {j n : Nat} {t : Ty} (nz : s.blocks.size ≠ 0)
  (args : Logic.Indexed.Automatic.Pointers.Clauses p s es xs) (len : j + xs.length = n) (info : Info) (k : Code)
  (vs : Stack) :
  Logic.To p
    (State.live (scalarItems info s.addr t.ptr j es k) vs
      (s.install (Logic.Indexed.Automatic.Site.building n j cells t.ptr)))
    (State.live k vs
      (s.install
        (Logic.Indexed.Automatic.Pointers.active t n (Logic.Indexed.Automatic.Pointers.initialized j cells xs))))

Theseus.Logic.Indexed.Automatic.Pointers.execute {s : Logic.Indexed.Automatic.Site} {xs : List Addr} {es : List Expr}
  {p : Program} {t : Ty} {loc : String} (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2 ^ 31)
  (size : xs.length < 2 ^ 32) (positive : 0 < xs.length) (args : Logic.Indexed.Automatic.Pointers.Clauses p s es xs) :
  Logic.Exec p (Logic.Indexed.Automatic.Pointers.statement s.id loc t es) s.before
    (Logic.Indexed.Automatic.Pointers.after s t xs)

Theseus.Logic.Indexed.Automatic.Pointers.slot {s : Logic.Indexed.Automatic.Site} {x : Addr} {xs : List Addr} {i : Nat}
  {t : Ty} (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) (h : xs[i]? = some x) :
  Logic.Indexed.Slot (Logic.Indexed.Automatic.Pointers.after s t xs) { block := s.blocks.size, index := i }
    (Logic.Indexed.Automatic.Pointers.result t xs) 0 t.ptr Phase.live (Value.ptr x)

Theseus.Logic.Indexed.Automatic.Pointers.issue {s : Logic.Indexed.Automatic.Site} {xs : List Addr} {t : Ty}
  {γ : Iris.GName} (nz : s.blocks.size ≠ 0) (rt : s.before.constantFloor = none) :
  Logic.Indexed.heap γ s.before ⊢
    |==>
      (Logic.Indexed.heap γ (Logic.Indexed.Automatic.Pointers.after s t xs) ∗
        Logic.Indexed.owner γ s.blocks.size Storage.auto t.ptr xs.length ∗
          Logic.Indexed.region γ s.addr 0 t.ptr (List.map Value.ptr xs))

Theseus.Logic.Indexed.Invocation.template1 {γ : Iris.GName} {p : Program} {name : String} {m : Memory}
  {P : Logic.Assertion} {k : Code} {vs : Stack} {Q : Logic.Ensures} {i : Info} {e : Expr} {x : Value}
  (invoke : Logic.Indexed.Invocation γ p name [x] m P k vs Q) (arg : Logic.Eval p e m x m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.specialization i name [e]) :: k) vs m) m P k vs Q

Theseus.Library.RefArray.Call.launch {m : Memory} {s : Library.RefArray.Site} {d : Library.RefArray.Template}
  {δ : Library.RefArray.Symbols} {p : Program} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  (h : Library.RefArray.Layout m d s) (fresh : δ.Fresh)
  (code : List.find? (fun x => x.name == d.exchangeFn) p.funcs = some (Library.RefArray.Source.exchange d δ))
  (hd : gather order stack = ([Value.loc s.loc], vs)) :
  Logic.To p (State.live (Instr.invoke i d.exchangeFn order :: k) stack m)
    (State.live (Library.RefArray.Call.entry d δ k) vs (Library.RefArray.Call.params m s δ).enter)

Theseus.Library.RefArray.Call.finish {m : Memory} {s : Library.RefArray.Site} {d : Library.RefArray.Template}
  {δ : Library.RefArray.Symbols} {p : Program} {u : Addr} {n : Nat} {vs : Stack} {k : Code} :
  Logic.To p
    (State.live (Instr.leave :: Instr.endCall d.exchangeFn Ty.void :: k) vs
      (Library.RefArray.Call.stage m s δ (Library.RefArray.Call.temp d δ u) n))
    (State.live k (Value.unit :: vs) (Library.Method.padded m (n + 1)))

Theseus.Library.RefArray.Call.commute {m : Memory} {s : Library.RefArray.Site} {δ : Library.RefArray.Symbols} {a : Addr}
  {n : Nat} {b c : Block} {g : Nat} {t : Ty} {v w : Value} (h : Logic.Indexed.Slot m a c g t Phase.live v) :
  Logic.Indexed.put (Library.RefArray.Call.stage m s δ b n) a c w =
    Library.RefArray.Call.stage (Logic.Indexed.put m a c w) s δ b n

Theseus.Library.RefArray.Call.save {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {δ : Library.RefArray.Symbols} {α : Type} {E : Library.RefArray.Element α} {x : α}
  {b : Block} {vs : Stack} {k : Code} (ops : Library.RefArray.Operations p d) (h : Library.RefArray.Layout m d s)
  (fresh : δ.Fresh) (left : Library.RefArray.Cell m s E b 0 x) (room : m.blocks.size + 3 ≤ 2 ^ 31)
  (phase : Logic.Object.Ordinary k) :
  Logic.To p
    (State.live (Instr.exec (Library.RefArray.Source.save d δ) :: k) vs (Library.RefArray.Call.params m s δ).enter)
    (State.live k vs (Library.RefArray.Call.stage m s δ (Library.RefArray.Call.temp d δ (E.loc x)) 2))

Theseus.Library.RefArray.Call.minus {p : Program} {d : Library.RefArray.Template} {m : Memory} {n : Nat}
  (lo : 2 ≤ d.capacity) (hi : d.capacity < 2 ^ 31) (idx : n + 1 = d.capacity) (pos other : String) :
  Logic.Eval p (Library.RefArray.Source.lastIndex d pos other) m (Value.num ↑n) m

Theseus.Library.RefArray.Call.write_first {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {δ : Library.RefArray.Symbols} {α : Type} {E : Library.RefArray.Element α} {x y : α}
  {n : Nat} {b : Block} {u : Addr} (ops : Library.RefArray.Operations p d) (h : Library.RefArray.Layout m d s)
  (fresh : δ.Fresh) (cap : 2 ≤ d.capacity ∧ d.capacity < 2 ^ 31) (idx : n + 1 = d.capacity)
  (edges : Library.RefArray.Endpoints m s E b n x y) (room : m.blocks.size + 7 ≤ 2 ^ 31) :
  Logic.Indexed.OrdinaryEval p (Library.RefArray.Source.first d δ)
    (Library.RefArray.Call.stage m s δ (Library.RefArray.Call.temp d δ u) 2) (Value.loc s.base)
    (Library.RefArray.Call.stage (Logic.Indexed.put m s.base b (E.pointer y)) s δ (Library.RefArray.Call.temp d δ u) 6)

Theseus.Library.RefArray.Call.write_last {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {δ : Library.RefArray.Symbols} {α : Type} {E : Library.RefArray.Element α} {y : α}
  {n : Nat} {b : Block} {u : Addr} (ops : Library.RefArray.Operations p d) (h : Library.RefArray.Layout m d s)
  (fresh : δ.Fresh) (cap : 2 ≤ d.capacity ∧ d.capacity < 2 ^ 31) (idx : n + 1 = d.capacity)
  (right : Library.RefArray.Cell m s E b n y) (room : m.blocks.size + 9 ≤ 2 ^ 31) :
  Logic.Indexed.OrdinaryEval p (Library.RefArray.Source.last d δ)
    (Library.RefArray.Call.stage m s δ (Library.RefArray.Call.temp d δ u) 6) (Value.loc (s.addr n))
    (Library.RefArray.Call.stage (Logic.Indexed.put m (s.addr n) b (Value.ptr u)) s δ (Library.RefArray.Call.temp d δ u)
      8)

Theseus.Library.RefArray.algorithm {p : Program} {d : Library.RefArray.Template} {m : Memory}
  {s : Library.RefArray.Site} {δ : Library.RefArray.Symbols} {α : Type} {E : Library.RefArray.Element α} {x y : α}
  {n : Nat} {b : Block} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  (ops : Library.RefArray.Operations p d) (fresh : δ.Fresh) (cap : 2 ≤ d.capacity ∧ d.capacity < 2 ^ 31)
  (code : List.find? (fun x => x.name == d.exchangeFn) p.funcs = some (Library.RefArray.Source.exchange d δ))
  (h : Library.RefArray.Layout m d s) (idx : n + 1 = d.capacity) (edges : Library.RefArray.Endpoints m s E b n x y)
  (hd : gather order stack = ([Value.loc s.loc], vs)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 9 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i d.exchangeFn order :: k) stack m)
    (State.live k (Value.unit :: vs) (Library.Method.padded (Library.RefArray.swapped m s E b n x y) 9))

Theseus.Library.RefArray.Action.only_slots {s : Library.RefArray.Site} {a : Library.RefArray.Action} {j : Nat} :
  Library.RefArray.Action.writes s a j → s.writes j

Theseus.Library.RefArray.Transition.length {α : Type} {E : Library.RefArray.Element α} {s : Library.RefArray.Site}
  {xs ys : List α} {a : Library.RefArray.Action} {v : Value} (t : Library.RefArray.Transition s E xs a v ys) :
  ys.length = xs.length

Theseus.Library.RefArray.Transition.permutation {α : Type} {E : Library.RefArray.Element α} {s : Library.RefArray.Site}
  {xs ys : List α} {a : Library.RefArray.Action} {v : Value} (t : Library.RefArray.Transition s E xs a v ys) :
  ys.Perm xs

Theseus.Library.RefArray.Spec.exchange {α : Type} {V : Library.RefArray.View α} {E : Library.RefArray.Element α}
  {p : Program} {s : Library.RefArray.Site} {m : Memory} {d : Library.RefArray.Template} {γ : Iris.GName} {k : Code}
  {vs : Stack} {i : Info} {e : Expr} {x y : α} {xs : List α} (spec : Library.RefArray.Spec p d V E) (h : V.live m d s)
  (ok : Library.RefArray.Handles m d s E (Library.RefArray.ends x xs y)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 9 ≤ 2 ^ 31) (arg : Logic.Eval p e m (Value.loc s.loc) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.specialization i d.exchangeFn [e]) :: k) vs m) m
    (V.own γ s E (Library.RefArray.ends x xs y)) k vs
    (Library.RefArray.post V γ m d s E Library.RefArray.Action.exchange Value.unit (Library.RefArray.ends y xs x))

Theseus.Library.RefArray.Spec.access {α : Type} {V : Library.RefArray.View α} {E : Library.RefArray.Element α}
  {p : Program} {s : Library.RefArray.Site} {m : Memory} {d : Library.RefArray.Template} {γ : Iris.GName} {k : Code}
  {vs : Stack} {i : Info} {e r : Expr} {x : α} {xs : List α} {j : Nat} (spec : Library.RefArray.Spec p d V E)
  (h : V.live m d s) (ok : Library.RefArray.Handles m d s E xs) (idx : xs[j]? = some x)
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2 ^ 31) (self : Logic.Eval p e m (Value.ptr s.loc) m)
  (arg : Logic.Eval p r m (Value.num ↑j) m) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (Expr.call i d.atFn [e, r]) :: k) vs m) m (V.own γ s E xs) k vs
    (Library.RefArray.post V γ m d s E (Library.RefArray.Action.atRef j) (Value.loc (E.loc x)) xs)

Theseus.Library.RefArray.representation {α : Type} (d : Library.RefArray.Template) (E : Library.RefArray.Element α) :
  Library.RefArray.Representation Library.RefArray.concrete d E

Theseus.Library.RefArray.generic {α : Type} {V : Library.RefArray.View α} {E : Library.RefArray.Element α}
  {d : Library.RefArray.Template} {p : Program} {δ : Library.RefArray.Symbols} (type : d.toTypeName = E.name)
  (repr : Library.RefArray.Representation V d E) (ops : Library.RefArray.Operations p d) (fresh : δ.Fresh)
  (cap : 2 ≤ d.capacity ∧ d.capacity < 2 ^ 31)
  (code : List.find? (fun x => x.name == d.exchangeFn) p.funcs = some (Library.RefArray.Source.exchange d δ)) :
  Library.RefArray.Spec p d V E

Theseus.Library.RefArray.implementation {α : Type} {d : Library.RefArray.Template} {p : Program}
  {δ : Library.RefArray.Symbols} (checked : Library.RefArray.Matches p d δ) (E : Library.RefArray.Element α)
  (type : d.toTypeName = E.name) : Library.RefArray.Spec p d Library.RefArray.concrete E

Theseus.Library.RefArray.numbers_spec {p : Program} (link : Header.Linked Library.RefArray.library p) (small : Bool) :
  Library.RefArray.Spec p
    (if small = true then Library.RefArray.Selection.int2 else Library.RefArray.Selection.int4).template
    Library.RefArray.concrete Library.RefArray.integers

Theseus.Library.RefArray.objects_spec {p : Program} (link : Header.Linked Library.RefArray.library p) (small : Bool)
  (q : Library.Mini.Plan) :
  Library.RefArray.Spec p
    (if small = true then Library.RefArray.Selection.tracked2 else Library.RefArray.Selection.tracked4).template
    Library.RefArray.concrete (Library.RefArray.objectsOf q)

Theseus.Library.RefArray.reject_mixed_model {p : Program} {q : Library.Mini.Plan}
  (V : Library.RefArray.View Library.Mini.Item) :
  ¬Library.RefArray.Spec p Library.RefArray.Selection.int2.template V (Library.RefArray.objectsOf q)

Theseus.Library.RefArray.reject_short {s : Library.RefArray.Site} (m : Memory) {x y : Library.RefArray.Number} :
  ¬Library.RefArray.Handles m Library.RefArray.Selection.int4.template s Library.RefArray.integers [x, y]

Theseus.Library.RefArray.aliases {s : Library.RefArray.Site} {q : Library.Mini.Plan} (x : Library.Mini.Item) :
  Library.RefArray.Transition s (Library.RefArray.objectsOf q) [x, x] Library.RefArray.Action.exchange Value.unit [x, x]

Theseus.Library.RefArray.reject_wrong_order {s : Library.RefArray.Site} {q : Library.Mini.Plan}
  {x y : Library.Mini.Item} (different : x ≠ y) :
  ¬Library.RefArray.Transition s (Library.RefArray.objectsOf q) [x, y] Library.RefArray.Action.exchange Value.unit
      [x, y]

Theseus.Library.RefArray.History.append {α : Type} {s : Library.RefArray.Site} {E : Library.RefArray.Element α}
  {xs ys zs : List α} {log tail : List (Library.RefArray.Action × Value)}
  (first : Library.RefArray.History s E xs log ys) (second : Library.RefArray.History s E ys tail zs) :
  Library.RefArray.History s E xs (log ++ tail) zs

Theseus.Library.RefArray.History.permutation {α : Type} {s : Library.RefArray.Site} {E : Library.RefArray.Element α}
  {xs ys : List α} {log : List (Library.RefArray.Action × Value)} (h : Library.RefArray.History s E xs log ys) :
  ys.Perm xs

Theseus.Library.RefArray.History.involution {α : Type} {s : Library.RefArray.Site} {E : Library.RefArray.Element α}
  (x y : α) (mid : List α) (k : Nat) :
  Library.RefArray.History s E (Library.RefArray.ends x mid y)
    (List.replicate (2 * k) (Library.RefArray.Action.exchange, Value.unit)) (Library.RefArray.ends x mid y)

Theseus.Library.RefArray.Trace.invoke {α : Type} {s : Library.RefArray.Site} {E : Library.RefArray.Element α}
  {xs ys : List α} {a : Library.RefArray.Action} {v : Value} {p : Program} {d : Library.RefArray.Template}
  {V : Library.RefArray.View α} {sc : List Scope} {m : Memory} {k : Code} {vs : Stack} {γ : Iris.GName}
  (spec : Library.RefArray.Spec p d V E) (src : Library.RefArray.Trace.Inputs p d V s sc)
  (step : Library.RefArray.Transition s E xs a v ys) (live : V.live m d s) (ok : Library.RefArray.Handles m d s E xs)
  (scope : m.scopes = sc) (phase : Logic.Object.Ordinary k) (room : m.blocks.size + a.cost ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p (State.live (Instr.eval (src.call a) :: k) vs m) m (V.own γ s E xs) k vs
    (Library.RefArray.post V γ m d s E a v ys)

Theseus.Library.RefArray.Trace.run {α : Type} {s : Library.RefArray.Site} {E : Library.RefArray.Element α}
  {xs ys : List α} {log : List (Library.RefArray.Action × Value)} {p : Program} {d : Library.RefArray.Template}
  {V : Library.RefArray.View α} {sc : List Scope} {m : Memory} {k : Code} {vs : Stack} {γ : Iris.GName} {w : Logic.Word}
  {Φ : Logic.Post} {R : Logic.Assertion} (spec : Library.RefArray.Spec p d V E)
  (src : Library.RefArray.Trace.Inputs p d V s sc) (history : Library.RefArray.History s E xs log ys)
  (live : V.live m d s) (ok : Library.RefArray.Handles m d s E xs) (scope : m.scopes = sc)
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + Library.RefArray.Trace.budget log ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live out d s →
        Library.RefArray.Handles out d s E ys →
          Logic.Indexed.Changes m out (Library.RefArray.Trace.budget log) s.writes →
            Logic.Indexed.heap γ out ∗ V.own γ s E ys ∗ R ⊢
              Logic.wp p (State.live k (Library.RefArray.Trace.replies log vs) out) w Φ) :
  Logic.Indexed.heap γ m ∗ V.own γ s E xs ∗ R ⊢ Logic.wp p (State.live (src.code log ++ k) vs m) w Φ

Theseus.Library.RefArray.Selection.layout (c : Library.RefArray.Selection) :
  Library.PointerAggregate.Layout c.template.aggregate

Theseus.Library.RefArray.Local.decay {α : Type} {E : Library.RefArray.Element α} {xs : List α}
  {f : Library.RefArray.Local} {d : Library.RefArray.Template} {p : Program} {i j : Info}
  (distinct : f.data.id ≠ f.name) (nz : f.extent ≠ 0) (length : xs.length = d.capacity) (positive : 0 < d.capacity) :
  have m := (f.frame (Library.RefArray.storage d E xs)).started d.aggregate;
  Logic.Eval p (Expr.cast i "ArrayToPointerDecay" (Expr.var j f.data.id)) m (Value.ptr f.data.addr) m

Theseus.Library.RefArray.Local.layout {α : Type} {E : Library.RefArray.Element α} {xs : List α}
  {f : Library.RefArray.Local} {d : Library.RefArray.Template} (nz : f.extent ≠ 0)
  (rt : f.data.before.constantFloor = none) (length : xs.length = d.capacity) (positive : 0 < d.capacity) :
  Library.RefArray.Layout (f.after d (Library.RefArray.storage d E xs)) d (f.site d)

Theseus.Library.RefArray.setup {α : Type} {E : Library.RefArray.Element α} {d : Library.RefArray.Template} {p : Program}
  {δ : Library.RefArray.Symbols} (checked : Library.RefArray.Matches p d δ)
  (layout : Library.PointerAggregate.Layout d.aggregate) : Library.RefArray.Setup p d Library.RefArray.concrete E

Theseus.Library.RefArray.setup_link {α : Type} {E : Library.RefArray.Element α} {p : Program}
  (link : Header.Linked Library.RefArray.library p) (c : Library.RefArray.Selection) :
  Library.RefArray.Setup p c.template Library.RefArray.concrete E

Theseus.Library.RefArray.Initial.issue {α : Type} {p : Program} {V : Library.RefArray.View α}
  {f : Library.RefArray.Local} {d : Library.RefArray.Template} {E : Library.RefArray.Element α} {γ : Iris.GName}
  {xs : List α} {es : List Expr} (setup : Library.RefArray.Setup p d V E) (h : Library.RefArray.Initial p f d E xs es) :
  Logic.Indexed.heap γ f.data.before ⊢
    |==>
      (Logic.Indexed.heap γ (f.after d (Library.RefArray.storage d E xs)) ∗
        V.own γ (f.site d) E xs ∗ Library.RefArray.Local.receipt γ f d)

Theseus.Library.RefArray.Initial.publish {α : Type} {p : Program} {V : Library.RefArray.View α}
  {f : Library.RefArray.Local} {d : Library.RefArray.Template} {E : Library.RefArray.Element α} {γ : Iris.GName}
  {xs : List α} {es : List Expr} {k : Code} {vs : Stack} {R : Logic.Assertion} {Φ : Logic.Post}
  (setup : Library.RefArray.Setup p d V E) (h : Library.RefArray.Initial p f d E xs es) (arr loc useAt : String)
  (next :
    ∀ (out : Memory),
      out = f.after d (Library.RefArray.storage d E xs) →
        V.live out d (f.site d) →
          Library.RefArray.Handles out d (f.site d) E xs →
            Logic.Indexed.heap γ out ∗ V.own γ (f.site d) E xs ∗ Library.RefArray.Local.receipt γ f d ∗ R ⊢
              Logic.wp p (State.live k vs out) [] Φ) :
  Logic.Indexed.heap γ f.data.before ∗ R ⊢
    Logic.wp p
      (State.live
        (Instr.exec (Logic.Indexed.Automatic.Pointers.statement f.data.id arr d.type es) ::
          Instr.exec (f.init d loc useAt) :: k)
        vs f.data.before)
      [] Φ

Theseus.Library.RefArray.Local.issue_entries {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {γ : Iris.GName} (rt : f.data.before.constantFloor = none) :
  Logic.Indexed.heap γ (f.data.install b) ⊢ |==> (Logic.Indexed.heap γ (f.after d b) ∗ Logic.tickets γ (f.entries d))

Theseus.Library.RefArray.Local.Earlier.actions {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {n : Nat} (h : f.Earlier) (live : b.phase = Phase.live) :
  (Library.Method.padded (f.after d b) n).actions =
    ("", Value.loc (f.site d).loc) :: Memory.interleaveExits (f.extent :: f.earlier) f.pending

Theseus.Library.RefArray.Local.Earlier.leave {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {n : Nat} {p : Program} {k : Code} {vs : Stack} (h : f.Earlier) (live : b.phase = Phase.live) :
  Logic.To p (State.live (Instr.leave :: k) vs (Library.Method.padded (f.after d b) n))
    (State.live (f.tail k) vs (f.released d b n))

Theseus.Library.RefArray.Local.collect {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {n : Nat} {γ : Iris.GName} (rt : f.data.before.constantFloor = none) :
  Logic.Indexed.heap γ (Library.Method.padded (f.after d b) n) ∗ Logic.tickets γ (f.entries d) ⊢
    |==> Logic.Indexed.heap γ (f.released d b n)

Theseus.Library.RefArray.Local.discharge {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {n : Nat} {p : Program} {α : Type} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {γ : Iris.GName}
  {xs : List α} (setup : Library.RefArray.Setup p d V E) (nz : f.extent ≠ 0) (rt : f.data.before.constantFloor = none)
  (length : xs.length = d.capacity) (kind : b.storage = Storage.auto) (type : b.ty = some d.ptr)
  (extent : b.size = d.capacity) :
  Logic.Indexed.heap γ (Library.Method.padded (f.after d b) n) ∗
      V.own γ (f.site d) E xs ∗ Library.RefArray.Local.receipt γ f d ⊢
    |==> Logic.Indexed.heap γ (f.returned d b n)

Theseus.Library.RefArray.Local.normalize {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {m : Memory} {n : Nat} (step : Logic.Indexed.Changes (f.after d b) m n (f.site d).writes) :
  ∃ cells,
    m =
      Library.Method.padded
        (f.after d
          { storage := b.storage, phase := b.phase, localDecl := b.localDecl, owedAt := b.owedAt,
            generation := b.generation, ty := b.ty, size := b.size, fill := b.fill, cells := cells,
            scalarPrefix := b.scalarPrefix, variants := b.variants, fields := b.fields, position := b.position,
            destructor := b.destructor, recordBytes := b.recordBytes, elements := b.elements, pending := b.pending,
            arraySite := b.arraySite, rowSite := b.rowSite, whole := b.whole, derivedRoot := b.derivedRoot,
            zeroed := b.zeroed })
        n

Theseus.Library.RefArray.Local.close {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block} {n : Nat}
  {p : Program} {k : Code} {vs : Stack} :
  Logic.To p (State.live (Instr.destroy "" (Value.loc (f.site d).loc) :: k) vs (Library.Method.padded (f.after d b) n))
    (State.live k vs (f.released d b n))

Theseus.Library.RefArray.Local.destroy {f : Library.RefArray.Local} {d : Library.RefArray.Template} {b : Block}
  {n : Nat} {p : Program} {k : Code} {vs : Stack} (nz : f.extent ≠ 0) (simple : Library.ScalarExit.SimpleAs b d.ptr) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc f.data.addr) :: k) vs (f.released d b n))
    (State.live k vs (f.returned d b n))
```

## Copy growth, commit and rollback

```lean
Theseus.Library.Catch.errorBatch.member {j : Nat} {code : Int} {k : Logic.Key}
  (mem : k ∈ List.map Prod.fst (Library.Catch.errorBatch j code)) : k.fst = j

Theseus.Library.Catch.errorBatch.valid {j : Nat} {code : Int} {k : Logic.Key} {e : Logic.Entry} {out : Memory}
  (nz : j ≠ 0) (rt : out.constantFloor = none)
  (error : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock code)))
  (mem : (k, e) ∈ Library.Catch.errorBatch j code) : Logic.Indexed.Valid out k e

Theseus.Library.Catch.exchange {j : Nat} {code : Int} {m out : Memory} {γ : Iris.GName} {xs ys : Logic.Batch}
  {W : Nat → Prop} (cover : Logic.Indexed.Covers m xs W)
  (valid : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ ys → Logic.Indexed.Valid out k e)
  (unique : (List.map Prod.fst ys).Nodup) (owned : ∀ (k : Logic.Key), k ∈ List.map Prod.fst ys → W k.fst)
  (keep : ∀ (i : Nat), i < m.blocks.size → ¬W i → out.blocks[i]? = m.blocks[i]?) (fresh : m.blocks.size ≤ j)
  (nz : j ≠ 0) (away : ¬W j) (rt : out.constantFloor = none)
  (error : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock code))) :
  Logic.Indexed.heap γ m ∗ Logic.tickets γ xs ⊢
    |==> (Logic.Indexed.heap γ out ∗ Logic.tickets γ ys ∗ Library.Catch.rights γ j code)

Theseus.Library.EmptyScope.leave {m : Memory} {sc : Scope} {rest : List Scope} (scope : m.scopes = sc :: rest)
  (clean : Library.EmptyScope.reclaimed m) : m.leave = { blocks := m.blocks, scopes := rest }

Theseus.Library.LocalReference.runtime {mid : Memory} {sc : Scope} {rest : List Scope} {a : Addr} {id : String}
  (scopes : mid.scopes = sc :: rest) (rt : mid.constantFloor = none) :
  (Library.LocalReference.alias mid sc rest id a).constantFloor = none

Theseus.Library.LocalReference.lookup {mid : Memory} {sc : Scope} {rest : List Scope} {a : Addr} {id : String} :
  (Library.LocalReference.alias mid sc rest id a).lookup id = Except.ok (Value.loc a)

Theseus.Library.LocalReference.declare {m mid : Memory} {sc : Scope} {rest : List Scope} {p : Program} {e : Expr}
  {a : Addr} {b : Block} {id : String} {t : Ty} (eval : Logic.Eval p e m (Value.loc a) mid)
  (scopes : mid.scopes = sc :: rest) (present : mid.element a = Except.ok b)
  (simple :
    ∀ (k : Code) (vs : Stack),
      referenceCode { id := id, ty := t, isRef := true } e k vs m =
        State.live (Instr.eval e :: Instr.bind e.info { id := id, ty := t, isRef := true } :: k) vs m) :
  Logic.Exec p (Stmt.seq [Stmt.decl { id := id, ty := t, isRef := true } e]) m
    (Library.LocalReference.alias mid sc rest id a)

Theseus.Library.Mini.Transfer.Commit.bind {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {c : Library.Mini.Transfer.Commit} {sc : Scope} {rest : List Scope} (h : Library.Mini.Ready m s q)
  (ctx : Library.Mini.Context m s q) (scope : m.scopes = sc :: rest) :
  Logic.Exec p c.declaration m (c.named m s sc rest)

Theseus.Library.Mini.Transfer.Commit.lookup {m : Memory} {s t : Library.Mini.Site} {c : Library.Mini.Transfer.Commit}
  {sc : Scope} {rest : List Scope} (scope : m.scopes = sc :: rest) (ids : c.tmpId ≠ c.aliasId)
  (look : m.lookup c.tmpId = Except.ok (Value.loc t.loc)) :
  (c.named m s sc rest).lookup c.tmpId = Except.ok (Value.loc t.loc)

Theseus.Library.Mini.Transfer.Commit.run {p : Program} {m : Memory} {s t : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {c : Library.Mini.Transfer.Commit} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (tmp : Library.Mini.Ready m t v)
  (budget : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (shared : v.plan = q.plan)
  (apart : ∀ (j : Nat), q.owns s j → ¬v.owns t j) (ctx : Library.Mini.Context m s q) (scope : m.scopes = sc :: rest)
  (ids : c.tmpId ≠ c.aliasId) (look : m.lookup c.tmpId = Except.ok (Value.loc t.loc))
  (ordinary : Logic.Object.Ordinary k) (space : m.blocks.size + 2 * q.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.exec c.declaration :: Instr.exec (Stmt.eval c.call) :: k) vs m)
        (State.live k vs out) (Library.Mini.releases q.items) ∧
      Library.Reclaim (c.named m s sc rest) out (2 * q.size + 2) (Library.Mini.Transfer.writes s t q) q.dynamic ∧
        Library.Mini.Ready out s v ∧
          Library.Mini.Ready out t (Library.Mini.State.empty v.plan) ∧
            Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Transfer.Commit.cleanup {p : Program} {m : Memory} {t : Library.Mini.Site} {r : Library.Mini.Plan}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} {j : Nat} {block : Block}
  (link : Header.Linked Library.Mini.library p) (tmp : Library.Mini.Ready m t (Library.Mini.State.empty r))
  (budget : Library.Mini.PlanAt m r b) (legal : b.Legal) (scope : Library.Mini.Copy.ScopeOf m t j) (free : ¬t.owns j)
  (external : ¬r.owns j) (simple : Library.ScalarExit.Simple block) (nz : j ≠ 0)
  (count : m.blocks[j]? = some (some block)) (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Instr.leave :: k) vs m) (State.live (Instr.expire :: k) vs out) [t.entry] ∧
      Library.Reclaim m out 2 (Library.Mini.Transfer.Commit.touched t j r) (Library.Mini.Transfer.Commit.locals t j) ∧
        Library.Mini.PlanAt out r b

Theseus.Library.Mini.Transfer.Commit.finish {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q v : Library.Mini.State} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {sc : Scope} {rest : List Scope}
  {j : Nat} {block : Block} {c : Library.Mini.Transfer.Commit} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (tmp : Library.Mini.Ready m t v) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (shared : v.plan = q.plan) (apart : ∀ (a : Nat), q.owns s a → ¬v.owns t a)
  (ctx : Library.Mini.Context m s q) (scope : m.scopes = sc :: rest) (ids : c.tmpId ≠ c.aliasId)
  (look : m.lookup c.tmpId = Except.ok (Value.loc t.loc)) (ordinary : Logic.Object.Ordinary k)
  (space : m.blocks.size + 2 * q.size + 4 ≤ 2 ^ 31) (owned : sc.owned = [j, t.root])
  (exits : sc.exits = [(Library.Mini.dtorName, Value.loc t.loc)]) (outside : ¬q.touches s j) (free : ¬v.touches t j)
  (simple : Library.ScalarExit.Simple block) (nz : j ≠ 0) (count : m.blocks[j]? = some (some block)) :
  ∃ out,
    Logic.Segment p (State.live (Instr.exec c.declaration :: Instr.exec (Stmt.eval c.call) :: Instr.leave :: k) vs m)
        (State.live (Instr.expire :: k) vs out) (Library.Mini.releases q.items ++ [t.entry]) ∧
      Library.Reclaim (c.named m s sc rest) out (2 * q.size + 4) (Library.Mini.Transfer.Commit.footprint s t q j)
          (Library.Mini.Transfer.Commit.retired t q j) ∧
        Library.Mini.Ready out s v ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Grow.count_le (q : Library.Mini.State) (last : Option Library.Mini.Item) :
  q.size ≤ Library.Mini.Grow.count q last

Theseus.Library.Mini.Grow.count_max (q : Library.Mini.State) (last : Option Library.Mini.Item) :
  Library.Mini.Grow.count q last ≤ q.size + 1

Theseus.Library.Mini.Grow.Frontier.pointer {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State} {n : Nat}
  {last : Addr} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v 0)
  (h : Library.Mini.Ready m s q) (rt : mid.constantFloor = none) :
  Logic.Indexed.Slot mid { block := m.blocks.size + 2 } (Library.Method.param Library.Mini.ptrTy (Value.ptr last)) 0
    Library.Mini.ptrTy Phase.live (Value.ptr last)

Theseus.Library.Mini.Grow.Frontier.pointer_name {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {n : Nat} {last : Addr} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v 0) :
  mid.lookup "d18" = Except.ok (Value.loc { block := m.blocks.size + 2 })

Theseus.Library.Mini.Grow.Frontier.test {p : Program} {m mid : Memory} {s : Library.Mini.Site}
  {q v : Library.Mini.State} {n j : Nat} {k : Code} {vs : Stack}
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n { block := j }) mid v 0)
  (h : Library.Mini.Ready m s q) (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
  Logic.To p (State.live (Library.Mini.Grow.tail k) vs mid)
    (State.live
      (Instr.choose Library.Mini.Source.lastTest.info [Instr.exec (Stmt.block [Stmt.eval Library.Mini.Source.lastCall])]
          [Instr.exec Stmt.skip] ::
        Library.Mini.Grow.commitCode k)
      (boolean (j != 0) :: vs) mid)

Theseus.Library.Mini.Grow.Frontier.skip {p : Program} {m mid : Memory} {s : Library.Mini.Site}
  {q v : Library.Mini.State} {n : Nat} {k : Code} {vs : Stack}
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n Addr.null) mid v 0) (h : Library.Mini.Ready m s q)
  (guarded : m.blocks[0]? = some none) (rt : mid.constantFloor = none) :
  Logic.To p (State.live (Library.Mini.Grow.tail k) vs mid) (State.live (Library.Mini.Grow.commitCode k) vs mid)

Theseus.Library.Mini.Grow.Frontier.entry {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State} {n : Nat}
  {x : Library.Mini.Item} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n x.loc) mid v 0)
  (h : Library.Mini.Ready m s q) (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q x)
  (rt : mid.constantFloor = none) :
  Library.Mini.Tracked.Members mid.enter v.plan x ∧ Logic.Fits x.value ∧ ∀ (j : Nat), x.owns j → ¬v.plan.owns j

Theseus.Library.Mini.Grow.Frontier.call {p : Program} {m mid : Memory} {s : Library.Mini.Site}
  {q v : Library.Mini.State} {n : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {x : Library.Mini.Item}
  {stop : State} (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n x.loc) mid v 0)
  (h : Library.Mini.Ready m s q)
  (f :
    Library.Mini.Copy.Frame mid s q (Library.Mini.Grow.temp m s q n x.loc).f.site v
      (Library.Mini.Grow.idx (Library.Mini.Grow.temp m s q n x.loc)) b)
  (guarded : m.blocks[0]? = some none) (source : Library.Mini.Tracked.Members mid.enter v.plan x)
  (ne : Library.Mini.Grow.lastInvoke mid (Library.Mini.Grow.temp m s q n x.loc).f.site x k vs ≠ stop)
  (run : Logic.To p (Library.Mini.Grow.lastInvoke mid (Library.Mini.Grow.temp m s q n x.loc).f.site x k vs) stop) :
  Logic.To p (State.live (Library.Mini.Grow.tail k) vs mid) stop

Theseus.Library.Mini.Grow.Frontier.refused {mid out : Memory} {v : Library.Mini.State} {g : Library.Mini.Growth}
  {d : Nat} (a : Library.Mini.Grow.Frontier g mid v 0) (step : Logic.Indexed.Changes mid out d v.plan.owns) :
  Library.Mini.Grow.Frontier g out v d

Theseus.Library.Mini.Grow.last_failed {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {n d : Nat} {b c paid : Library.Mini.Budget} {k : Code} {vs : Stack} {x : Library.Mini.Item} {code : Int}
  {start : State} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n x.loc) mid v 0)
  (f :
    Library.Mini.Copy.Frame mid s q (Library.Mini.Grow.temp m s q n x.loc).f.site v
      (Library.Mini.Grow.idx (Library.Mini.Grow.temp m s q n x.loc)) paid)
  (guarded : m.blocks[0]? = some none) (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q x)
  (steps : Library.Mini.Copy.Passed (b.spend Library.Mini.Charge.allocation) v.size paid)
  (stop : Library.Mini.Copy.Refused paid d code c) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31)
  (toLast : Logic.To p start (State.live (Library.Mini.Grow.tail k) vs mid)) :
  Library.Mini.Grow.Failure p start m s q b k vs (q.size + 1)

Theseus.Library.Mini.Grow.Frontier.pushed {mid out : Memory} {v : Library.Mini.State} {g : Library.Mini.Growth}
  {x : Library.Mini.Item} (a : Library.Mini.Grow.Frontier g mid v 0)
  (step : Library.Added mid out 7 (v.touches g.f.site) (Library.Mini.Append.nextItem mid x).owns) :
  Library.Mini.Grow.Frontier g out (v.push (Library.Mini.Append.nextItem mid x)) 0

Theseus.Library.Mini.Grow.last_success {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {n : Nat} {paid : Library.Mini.Budget} {k : Code} {vs : Stack} {x : Library.Mini.Item}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n x.loc) mid v 0)
  (f :
    Library.Mini.Copy.Frame mid s q (Library.Mini.Grow.temp m s q n x.loc).f.site v
      (Library.Mini.Grow.idx (Library.Mini.Grow.temp m s q n x.loc)) paid)
  (guarded : m.blocks[0]? = some none) (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q x)
  (ok : paid.allocations ≠ 0) (available : paid.copies ≠ 0) (eq : v.size = q.size) (space : q.size + 1 ≤ n)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Library.Mini.Grow.tail k) vs mid) (State.live (Library.Mini.Grow.commitCode k) vs out) ∧
      Library.Mini.Grow.Pending (Library.Mini.Grow.temp m s q n x.loc) out (v.push (Library.Mini.Append.nextItem mid x))
        (Library.Mini.Append.nextBudget paid) q.size

Theseus.Library.Mini.Grow.finish_prefix {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program}
  {k : Code} {vs : Stack} {n : Nat} {last : Option Library.Mini.Item} {b : Library.Mini.Budget} {start : State}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (prefix' : Library.Mini.Grow.Prefix p start m s q n (Library.Mini.Grow.arg last) b k vs)
  (guarded : m.blocks[0]? = some none) (input : Library.Mini.Grow.Input Library.Mini.Tracked.Members m s q last)
  (space : Library.Mini.Grow.count q last ≤ n) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31) :
  Library.Mini.Grow.Filled p start m s q n last b k vs ∨
    Library.Mini.Grow.Failure p start m s q b k vs (Library.Mini.Grow.count q last)

Theseus.Library.Mini.Grow.fill {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program} {k : Code}
  {vs stack : Stack} {i : Info} {order : List Nat} {n : Nat} {last : Option Library.Mini.Item} {b : Library.Mini.Budget}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (guarded : m.blocks[0]? = some none)
  (input : Library.Mini.Grow.Input Library.Mini.Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ Library.Mini.limit)
  (space : Library.Mini.Grow.count q last ≤ n)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr (Library.Mini.Grow.arg last)], vs))
  (ordinary : Logic.Object.Ordinary k) (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 23 ≤ 2 ^ 31) :
  have initial := State.live (Instr.invoke i Library.Mini.growName order :: k) stack m;
  Library.Mini.Grow.Filled p initial m s q n last b k vs ∨
    Library.Mini.Grow.Failure p initial m s q b k vs (Library.Mini.Grow.count q last)

Theseus.Library.Mini.Grow.index_owned {g : Library.Mini.Growth} (empty : g.f.sc = { }) :
  (Library.Mini.Grow.indexed g (Library.Mini.Grow.idx g)).owned = [Library.Mini.Grow.idx g, g.f.site.root]

Theseus.Library.Mini.Grow.Pending.old {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {last : Addr} (h : Library.Mini.Ready m s q)
  (f : Library.Mini.Grow.Pending (Library.Mini.Grow.temp m s q n last) mid v b q.size) : Library.Mini.Ready mid s q

Theseus.Library.Mini.Grow.Pending.context {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {last : Addr} (h : Library.Mini.Ready m s q)
  (f : Library.Mini.Grow.Pending (Library.Mini.Grow.temp m s q n last) mid v b q.size) : Library.Mini.Context mid s q

Theseus.Library.Mini.Grow.publish {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {last : Addr} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (f : Library.Mini.Grow.Pending (Library.Mini.Grow.temp m s q n last) mid v b q.size)
  (ordinary : Logic.Object.Ordinary k) (room : mid.blocks.size + 2 * q.size + 4 ≤ 2 ^ 31) :
  have g := Library.Mini.Grow.temp m s q n last;
  ∃ out,
    Logic.Segment p (State.live (Library.Mini.Grow.commitCode k) vs mid)
        (State.live (Instr.expire :: Instr.endCall Library.Mini.growName Ty.void :: k) vs out)
        (Library.Mini.releases q.items ++ [g.f.site.entry]) ∧
      Library.Mini.Grow.Committed g mid out s q ∧
        Library.Mini.Ready out s v ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Grow.Committed.expire {p : Program} {mid out : Memory} {s : Library.Mini.Site}
  {q : Library.Mini.State} {k : Code} {vs : Stack} {g : Library.Mini.Growth}
  (done : Library.Mini.Grow.Committed g mid out s q) (empty : g.f.sc = { }) :
  Logic.To p (State.live (Instr.expire :: k) vs out) (State.live k vs (Library.Mini.Grow.afterScope g out))

Theseus.Library.Mini.Grow.Committed.keep {mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State} {j : Nat}
  {g : Library.Mini.Growth} (done : Library.Mini.Grow.Committed g mid out s q)
  (a : Library.Mini.Grow.Frontier g mid v 0) (lt : j < g.f.bs.size) (free : ¬q.touches s j) :
  out.blocks[j]? = mid.blocks[j]?

Theseus.Library.Mini.Grow.Committed.returning {m mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {n : Nat} {last : Addr} (done : Library.Mini.Grow.Committed (Library.Mini.Grow.temp m s q n last) mid out s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v 0) (h : Library.Mini.Ready m s q) :
  Library.Mini.Grow.Returning m s n last (Library.Mini.Grow.afterScope (Library.Mini.Grow.temp m s q n last) out)

Theseus.Library.Mini.Grow.Committed.holes_after {mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {j : Nat} {g : Library.Mini.Growth} (done : Library.Mini.Grow.Committed g mid out s q)
  (a : Library.Mini.Grow.Frontier g mid v 0) (lo : g.f.bs.size ≤ j) (hi : j < out.blocks.size) (free : ¬v.dynamic j) :
  out.blocks[j]? = some none

Theseus.Library.Mini.Grow.completed_once (m : Memory) {xs : List Library.Mini.Item} (ok : Library.Mini.separated xs) :
  List.Nodup (Library.Mini.Grow.completedEvents m xs)

Theseus.Library.Mini.Grow.Completed.exact {m out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  (old : Library.Mini.Ready m s q) (current : Library.Mini.Ready out s v) (shared : v.plan = q.plan)
  (same : ∀ (j : Nat), j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?)
  (freed : ∀ (j : Nat), q.dynamic j → out.blocks[j]? = some none) : Library.Mini.Expired m out q.dynamic

Theseus.Library.Mini.Grow.Committed.close {m mid out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {last : Addr}
  (done : Library.Mini.Grow.Committed (Library.Mini.Grow.temp m s q n last) mid out s q)
  (a : Library.Mini.Grow.Frontier (Library.Mini.Grow.temp m s q n last) mid v 0) (h : Library.Mini.Ready m s q)
  (next : Library.Mini.Ready out s v) (budget : Library.Mini.PlanAt out q.plan b) :
  have final := Library.Mini.Grow.close m (Library.Mini.Grow.afterScope (Library.Mini.Grow.temp m s q n last) out);
  Library.Mini.Grow.Completed m final s q v (17 + 7 * v.size + 2 * q.size) ∧
    Library.Mini.Ready final s v ∧ Library.Mini.PlanAt final q.plan b

Theseus.Library.Mini.Grow.commit {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {last : Addr} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (f : Library.Mini.Grow.Pending (Library.Mini.Grow.temp m s q n last) mid v b q.size)
  (ordinary : Logic.Object.Ordinary k) (room : mid.blocks.size + 2 * q.size + 4 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Segment p (State.live (Library.Mini.Grow.commitCode k) vs mid) (State.live k (Value.unit :: vs) out)
        (Library.Mini.releases q.items ++ [(Library.Mini.Grow.temp m s q n last).f.site.entry]) ∧
      Library.Mini.Grow.Completed m out s q v (17 + 7 * v.size + 2 * q.size) ∧
        Library.Mini.Ready out s v ∧ Library.Mini.PlanAt out q.plan (Library.Mini.counted b q.items)

Theseus.Library.Mini.Grow.Filled.commit {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {n : Nat} {last : Option Library.Mini.Item} {b : Library.Mini.Budget} {k : Code} {vs : Stack} {start : State}
  (built : Library.Mini.Grow.Filled p start m s q n last b k vs) (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 9 * q.size + 24 ≤ 2 ^ 31) : Library.Mini.Grow.Success p start m s q n last b k vs

Theseus.Library.Mini.Grow.run {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Nat}
  {last : Option Library.Mini.Item} {b : Library.Mini.Budget} {k : Code} {vs stack : Stack} {i : Info}
  {order : List Nat} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (budget : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
  (input : Library.Mini.Grow.Input Library.Mini.Tracked.Members m s q last) (pos : 0 < n) (le : n ≤ Library.Mini.limit)
  (space : Library.Mini.Grow.count q last ≤ n)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n, Value.ptr (Library.Mini.Grow.arg last)], vs))
  (ordinary : Logic.Object.Ordinary k) (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 24 ≤ 2 ^ 31) :
  Library.Mini.Grow.Result p (State.live (Instr.invoke i Library.Mini.growName order :: k) stack m) m s q n last b k vs

Theseus.Library.Mini.Grow.enough {b c : Library.Mini.Budget} {n : Nat} (steps : Library.Mini.Copy.Passed b n c) :
  Library.Mini.Grow.Enough b n

Theseus.Library.Mini.Grow.insufficient {b c : Library.Mini.Budget} {d n : Nat} {code : Int} {i : Nat}
  {paid : Library.Mini.Budget} (steps : Library.Mini.Copy.Passed b i paid)
  (stop : Library.Mini.Copy.Refused paid d code c) (lt : i < n) : ¬Library.Mini.Grow.Enough b n

Theseus.Library.Mini.Grow.RolledBack.update {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b c : Library.Mini.Budget} {d j : Nat} {code : Int} {γ : Iris.GName}
  (step : Library.Mini.Grow.RolledBack m out q.plan d j code) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (charged : Library.Mini.PlanAt out q.plan c) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q c ∗ Library.Catch.rights γ j code)

Theseus.Library.Mini.Grow.Completed.update {m out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {b c : Library.Mini.Budget} {d : Nat} {γ : Iris.GName} (step : Library.Mini.Grow.Completed m out s q v d)
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b) (next : Library.Mini.Ready out s v)
  (charged : Library.Mini.PlanAt out q.plan c) :
  Logic.Indexed.heap γ m ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s v c)

Theseus.Library.Mini.Grow.table_rule {p : Program} {start : State} {m out : Memory} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {offset n : Nat} {last : Option Library.Mini.Item} {k : Code}
  {vs : Stack} {γ : Iris.GName} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (zero : b.allocations = 0)
  (path :
    Logic.To p start (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + offset + 11)) :: k) vs out))
  (step : Library.Mini.Grow.RolledBack m out q.plan (offset + 12) (m.blocks.size + offset + 11) 71)
  (old : Library.Mini.Ready out s q) (same : Library.Mini.PlanAt out q.plan b) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Grow.post Library.Mini.concrete Library.Mini.concretePlan γ m s q b n last offset)

Theseus.Library.Mini.Grow.normal_rule {p : Program} {start : State} {m out : Memory} {s : Library.Mini.Site}
  {q v : Library.Mini.State} {b paid : Library.Mini.Budget} {offset n : Nat} {last : Option Library.Mini.Item}
  {k : Code} {vs : Stack} {γ : Iris.GName} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (ok : b.allocations ≠ 0) (steps : Library.Mini.Copy.Passed (b.spend Library.Mini.Charge.allocation) v.size paid)
  (len : v.size = Library.Mini.Grow.count q last) (values : v.contents = Library.Mini.Grow.desired q last)
  (cap : v.cap = n)
  (path :
    Logic.Segment p start (State.live k (Value.unit :: vs) out)
      (Library.Mini.Grow.completedEvents (Library.Method.padded m offset) q.items))
  (step : Library.Mini.Grow.Completed m out s q v (offset + (17 + 7 * v.size + 2 * q.size)))
  (next : Library.Mini.Ready out s v) (charge : Library.Mini.PlanAt out q.plan (Library.Mini.counted paid q.items)) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Grow.post Library.Mini.concrete Library.Mini.concretePlan γ m s q b n last offset)

Theseus.Library.Mini.Grow.failure_rule {p : Program} {start : State} {m out : Memory} {s : Library.Mini.Site}
  {q v : Library.Mini.State} {b paid final : Library.Mini.Budget} {offset n d : Nat} {code : Int}
  {last : Option Library.Mini.Item} {k : Code} {vs : Stack} {γ : Iris.GName} (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (ok : b.allocations ≠ 0) (lt : v.size < Library.Mini.Grow.count q last)
  (contents : v.contents = List.take v.size q.contents)
  (steps : Library.Mini.Copy.Passed (b.spend Library.Mini.Charge.allocation) v.size paid)
  (stop : Library.Mini.Copy.Refused paid d code final)
  (path :
    Logic.Segment p start
      (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + offset + 13 + 7 * v.size + d)) :: k) vs out)
      (Library.Mini.Grow.events (Library.Method.padded m offset) v.items))
  (step :
    Library.Mini.Grow.RolledBack m out q.plan (offset + (16 + 9 * v.size + d))
      (m.blocks.size + offset + 13 + 7 * v.size + d) code)
  (old : Library.Mini.Ready out s q) (charge : Library.Mini.PlanAt out q.plan (Library.Mini.counted final v.items))
  (once : (Library.Mini.Grow.events (Library.Method.padded m offset) v.items).Nodup)
  (dead : ∀ (j : Nat), v.owns { id := "d19", root := m.blocks.size + offset + 3 } j → out.blocks[j]? = some none) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Grow.post Library.Mini.concrete Library.Mini.concretePlan γ m s q b n last offset)

Theseus.Library.Mini.Grow.implementation {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Grow.Spec p Library.Mini.concrete Library.Mini.concretePlan Library.Mini.Tracked.Members
```

## Tracked moves and self assignment

```lean
Theseus.Library.Mini.Tracked.update {x : Library.Mini.Item} {q : Library.Mini.Plan} {m : Memory}
  (h : Library.Mini.ItemAt m q x) (v : Int) :
  Library.Mini.ItemAt (Library.Mini.Tracked.replace m x v) q (Library.Mini.Tracked.changed x v)

Theseus.Library.Mini.Tracked.other {x y : Library.Mini.Item} {r : Library.Mini.Plan} {m : Memory}
  (h : Library.Mini.ItemAt m r y) (v : Int) (outside : ¬y.owns x.payload.block) :
  Library.Mini.ItemAt (Library.Mini.Tracked.replace m x v) r y

Theseus.Library.Mini.Tracked.effect {x : Library.Mini.Item} {q : Library.Mini.Plan} {m : Memory}
  (h : Library.Mini.ItemAt m q x) (v : Int) : Logic.Indexed.Changes m (Library.Mini.Tracked.replace m x v) 0 x.owns

Theseus.Library.Mini.Tracked.source {x : Library.Mini.Item} {q : Library.Mini.Plan} {m : Memory} {p : Program}
  {id : String} (h : Library.Mini.Tracked.Members m q x) (name : m.lookup id = Except.ok (Value.loc x.loc))
  (pos : String) :
  Logic.Eval p (Library.Mini.Source.sourceField pos id Library.Mini.Source.value) m (Value.loc x.payload) m

Theseus.Library.Mini.Tracked.reset {x : Library.Mini.Item} {q : Library.Mini.Plan} {m : Memory} {p : Program}
  {id : String} (h : Library.Mini.Tracked.Members m q x) (name : m.lookup id = Except.ok (Value.loc x.loc))
  (pos rhs : String) : Logic.Exec p (Library.Mini.Source.resetSource pos rhs id) m (Library.Mini.Tracked.replace m x 0)

Theseus.Library.Mini.Tracked.assign_value {x y : Library.Mini.Item} {q r : Library.Mini.Plan} {m : Memory} {p : Program}
  (dst : Library.Mini.Tracked.Members m q x) (src : Library.Mini.Tracked.Members m r y)
  (recv : Library.Mini.Tracked.Receiver m x) (name : m.lookup "d9" = Except.ok (Value.loc y.loc)) :
  Logic.Exec p Library.Mini.Source.transferValue m (Library.Mini.Tracked.replace m x y.value)

Theseus.Library.Mini.Tracked.Transfer.moved_from {x y : Library.Mini.Item} {r : Library.Mini.Plan} {m : Memory}
  (src : Library.Mini.ItemAt m r y) (apart : ∀ (j : Nat), x.owns j → ¬y.owns j) :
  Library.Mini.ItemAt (Library.Mini.Tracked.replace m x y.value) r y

Theseus.Library.Mini.Tracked.Transfer.branch {x y : Library.Mini.Item} {q r : Library.Mini.Plan} {m : Memory}
  {p : Program} (dst : Library.Mini.ItemAt m q x) (src : Library.Mini.ItemAt m r y)
  (apart : ∀ (j : Nat), x.owns j → ¬y.owns j) :
  Logic.Exec p Library.Mini.Source.assignBody (Library.Mini.Tracked.Transfer.inside m x y)
    (Library.Mini.Tracked.Transfer.inside (Library.Mini.Tracked.Transfer.transfer m x y) x y)

Theseus.Library.Mini.Tracked.Transfer.inside_at {m : Memory} {x y : Library.Mini.Item} {r : Library.Mini.Plan}
  (h : Library.Mini.ItemAt m r y) : Library.Mini.ItemAt (Library.Mini.Tracked.Transfer.inside m x y) r y

Theseus.Library.Mini.Tracked.Transfer.roots {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan}
  (h : Library.Mini.ItemAt m q x) : Library.Root m x.root Library.Mini.trackedTy

Theseus.Library.Mini.Tracked.Transfer.start {m : Memory} {x y : Library.Mini.Item} {q r : Library.Mini.Plan}
  {p : Program} {i : Info} {k : Code} {order : List Nat} {stack vs : Stack}
  (link : Header.Linked Library.Mini.library p) (dst : Library.Mini.ItemAt m q x) (src : Library.Mini.ItemAt m r y)
  (hd : gather order stack = ([Value.ptr x.loc, Value.loc y.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.trackedAssignName order :: k) stack m)
    (State.live
      (Instr.choose Library.Mini.Source.notSame.info [Instr.exec Library.Mini.Source.assignBody]
          [Instr.exec Stmt.skip] ::
        Library.Mini.Tracked.Transfer.result k)
      (boolean (x.root != y.root) :: vs) (Library.Mini.Tracked.Transfer.inside m x y))

Theseus.Library.Mini.Tracked.Transfer.finish {m : Memory} {x y : Library.Mini.Item} {q : Library.Mini.Plan}
  {p : Program} {k : Code} {vs : Stack} (dst : Library.Mini.ItemAt m q x) :
  Logic.To p (State.live (Library.Mini.Tracked.Transfer.result k) vs (Library.Mini.Tracked.Transfer.inside m x y))
    (State.live k (Value.loc x.loc :: vs) (Library.Method.padded m 1))

Theseus.Library.Mini.Tracked.Transfer.self {m : Memory} {x : Library.Mini.Item} {q : Library.Mini.Plan} {p : Program}
  {i : Info} {k : Code} {order : List Nat} {stack vs : Stack} (link : Header.Linked Library.Mini.library p)
  (dst : Library.Mini.ItemAt m q x) (hd : gather order stack = ([Value.ptr x.loc, Value.loc x.loc], vs))
  (ordinary : Logic.Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.trackedAssignName order :: k) stack m)
    (State.live k (Value.loc x.loc :: vs) (Library.Method.padded m 1))

Theseus.Library.Mini.Tracked.Transfer.post {m : Memory} {x y : Library.Mini.Item} {q r : Library.Mini.Plan}
  (dst : Library.Mini.ItemAt m q x) (src : Library.Mini.ItemAt m r y) (apart : ∀ (j : Nat), x.owns j → ¬y.owns j) :
  Library.Mini.ItemAt (Library.Mini.Tracked.Transfer.transfer m x y) q (Library.Mini.Tracked.changed x y.value) ∧
    Library.Mini.ItemAt (Library.Mini.Tracked.Transfer.transfer m x y) r (Library.Mini.Tracked.changed y 0) ∧
      Logic.Indexed.Changes m (Library.Mini.Tracked.Transfer.transfer m x y) 0
        (Library.Mini.Tracked.Transfer.writes x y)

Theseus.Library.Mini.Tracked.Transfer.assign {m : Memory} {x y : Library.Mini.Item} {q r : Library.Mini.Plan}
  {p : Program} {i : Info} {k : Code} {order : List Nat} {stack vs : Stack}
  (link : Header.Linked Library.Mini.library p) (dst : Library.Mini.ItemAt m q x) (src : Library.Mini.ItemAt m r y)
  (apart : ∀ (j : Nat), x.owns j → ¬y.owns j) (hd : gather order stack = ([Value.ptr x.loc, Value.loc y.loc], vs))
  (ordinary : Logic.Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.invoke i Library.Mini.trackedAssignName order :: k) stack m)
        (State.live k (Value.loc x.loc :: vs) out) ∧
      Logic.Indexed.Changes m out 1 (Library.Mini.Tracked.Transfer.writes x y) ∧
        Library.Mini.ItemAt out q (Library.Mini.Tracked.changed x y.value) ∧
          Library.Mini.ItemAt out r (Library.Mini.Tracked.changed y 0)

Theseus.Library.Mini.Tracked.Transfer.issue {γ : Iris.GName} {m out : Memory} {q r : Library.Mini.Plan}
  {x y : Library.Mini.Item} {xs : Logic.Batch} {W : Nat → Prop} (cover : Logic.Indexed.Covers m xs W)
  (dst : Library.Mini.ItemAt out q x) (src : Library.Mini.ItemAt out r y) (apart : ∀ (j : Nat), x.owns j → ¬y.owns j)
  (origin : ∀ (j : Nat), Library.Mini.Tracked.Transfer.writes x y j → W j ∨ m.blocks.size ≤ j)
  (keep : ∀ (j : Nat), j < m.blocks.size → ¬W j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Logic.tickets γ xs ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.Tracked.Transfer.pair Library.Mini.Tracked.concrete γ q r x y)

Theseus.Library.Mini.Tracked.Transfer.inspect {γ : Iris.GName} {m : Memory} {q r : Library.Mini.Plan}
  {x y : Library.Mini.Item} (dst : Library.Mini.ItemLayout m x) (src : Library.Mini.ItemLayout m y) :
  Logic.Indexed.heap γ m ∗ Library.Mini.Tracked.Transfer.pair Library.Mini.Tracked.concrete γ q r x y ⊢
    ⌜Library.Mini.ItemAt m q x ∧ Library.Mini.ItemAt m r y⌝

Theseus.Library.Mini.Tracked.Transfer.assignment {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Tracked.Transfer.Assignment p Library.Mini.Tracked.concrete

Theseus.Library.Mini.Tracked.Build.moved_x (f : Library.Mini.Tracked.Build) (src : Library.Mini.Item) :
  (f.moved src).x = f.x

Theseus.Library.Mini.Tracked.Build.move_start {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {i : Info} {k : Code} {vs : Stack} {s : String} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.ItemAt (f.m none) (f.q none) src) (room : f.x.root + 4 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) :
  Logic.To p
    (State.live
      (Instr.eval
          (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := s } Library.Mini.trackedMoveName
            [e]) ::
        Instr.heapObject i :: k)
      vs (f.m none).enter)
    (State.live (Instr.exec Library.Mini.Source.trackedMove.body :: f.endMove i k) vs
      (f.frame (Library.Mini.Tracked.Origin.ref "d8" src) 0))

Theseus.Library.Mini.Tracked.Build.moved_body {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  (h : Library.Mini.ItemAt (f.m none) (f.q none) src) :
  Library.Mini.Tracked.replace (f.moveBody src) src 0 = (f.moved src).moveBody src

Theseus.Library.Mini.Tracked.Build.move_body {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  (h : Library.Mini.ItemAt (f.m none) (f.q none) src) (v : f.value none = src.value) :
  Logic.Exec p Library.Mini.Source.trackedMove.body (f.frame (Library.Mini.Tracked.Origin.ref "d8" src) 0)
    ((f.moved src).frame (Library.Mini.Tracked.Origin.ref "d8" src) 2)

Theseus.Library.Mini.Tracked.Build.new_move {p : Program} {f : Library.Mini.Tracked.Build} {src : Library.Mini.Item}
  {e : Expr} {s t : String} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.ItemAt (f.m none) (f.q none) src) (v : f.value none = src.value)
  (room : (f.m none).blocks.size + 4 ≤ 2 ^ 31)
  (read : Logic.Eval p e (f.m none).enter (Value.loc src.loc) (f.m none).enter) :
  Logic.Eval p
    (Expr.newObj { ty := Library.Mini.ptrTy, cat := Cat.prvalue, atLoc := s } none
      (some
        (Expr.construct { ty := Library.Mini.trackedTy, cat := Cat.prvalue, atLoc := t } Library.Mini.trackedMoveName
          [e])))
    (f.m none).enter (Value.ptr f.x.loc) ((f.moved src).allocated 1).enter

Theseus.Library.Mini.Tracked.Transfer.complete {m : Memory} {q : Library.Mini.Plan} {x : Library.Mini.Item}
  (h : Library.Mini.ItemAt m q x) :
  Library.Mini.Tracked.Transfer.Constructed m (Library.Mini.Tracked.Transfer.after m q x) x ∧
    Library.Mini.ItemAt (Library.Mini.Tracked.Transfer.after m q x) q (Library.Mini.Tracked.Transfer.target m x) ∧
      Library.Mini.ItemAt (Library.Mini.Tracked.Transfer.after m q x) q (Library.Mini.Tracked.changed x 0)

Theseus.Library.Mini.Tracked.Transfer.constructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Tracked.Transfer.Constructor p Library.Mini.Tracked.concrete

Theseus.Library.Mini.Relocate.definition {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.reserveMoveName) p.funcs =
    some (Library.Mini.Source.reserveMove Library.Mini.Relocate.rest)
```

## Generic array clients with automatic storage

```lean
Theseus.Library.RefArray.Caller.prepare {p : Program} {m : Memory} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {t : Library.RefArray.Caller.Tail} {via : Option String} :
  Logic.To p (State.live (Instr.exec (t.result d f.name via) :: Library.RefArray.Caller.finish) [] m)
    (State.live (Instr.eval (t.get d f.name) :: t.follow via) [] m)

Theseus.Library.RefArray.Caller.read {p : Program} {m : Memory} {t : Library.RefArray.Caller.Tail} {a : Addr}
  {value : Int} (h : m.load (Value.loc a) = Except.ok (Value.num value)) :
  Logic.To p (State.live t.load [Value.loc a] m) (State.live Library.RefArray.Caller.leaving [Value.num value] m)

Theseus.Library.RefArray.Caller.project {p : Program} {m : Memory} {t : Library.RefArray.Caller.Tail} {a : Addr}
  {value : Int} {via : Option String} (h : Library.RefArray.Projection m a via value) :
  Logic.To p (State.live (t.follow via) [Value.loc a] m)
    (State.live (Instr.leave :: Library.RefArray.Caller.ending) [Value.num value] m)

Theseus.Library.RefArray.Caller.access {α : Type} {p : Program} {m : Memory} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {xs : List α} {x : α}
  {b : Block} {γ : Iris.GName} {R : Logic.Assertion} {Φ : Logic.Post} {t : Library.RefArray.Caller.Tail}
  (spec : Library.RefArray.Spec p d V E) (live : V.live m d (f.site d))
  (ok : Library.RefArray.Handles m d (f.site d) E xs) (sc : m.scopes = (f.after d b).scopes) (idx : xs[t.j]? = some x)
  (fits : Logic.Fits ↑t.j) (room : m.blocks.size + 2 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Logic.Indexed.Changes m out 2 (f.site d).writes →
        Logic.Indexed.heap γ out ∗ V.own γ (f.site d) E xs ∗ R ⊢
          Logic.wp p (State.live (Instr.leave :: Library.RefArray.Caller.ending) [Value.num (E.value x)] out) [] Φ) :
  Logic.Indexed.heap γ m ∗ V.own γ (f.site d) E xs ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (t.result d f.name E.via) :: Library.RefArray.Caller.finish) [] m) [] Φ

Theseus.Library.RefArray.Caller.exchange_many {α : Type} {p : Program} {m : Memory} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {xs : List α} {x y : α}
  {calls : List Library.RefArray.Caller.Call} {b : Block} {γ : Iris.GName} {R : Logic.Assertion} {Φ : Logic.Post}
  {k : Code} (spec : Library.RefArray.Spec p d V E) (live : V.live m d (f.site d))
  (ok : Library.RefArray.Handles m d (f.site d) E (Library.RefArray.ends x xs y)) (sc : m.scopes = (f.after d b).scopes)
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 9 * calls.length ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live out d (f.site d) →
        Library.RefArray.Handles out d (f.site d) E (Library.RefArray.Caller.swapped calls x xs y) →
          Logic.Indexed.Changes m out (9 * calls.length) (f.site d).writes →
            Logic.Indexed.heap γ out ∗ V.own γ (f.site d) E (Library.RefArray.Caller.swapped calls x xs y) ∗ R ⊢
              Logic.wp p (State.live k [] out) [] Φ) :
  Logic.Indexed.heap γ m ∗ V.own γ (f.site d) E (Library.RefArray.ends x xs y) ∗ R ⊢
    Logic.wp p (State.live (List.map (fun c => Instr.exec (Library.RefArray.Caller.call d f.name c)) calls ++ k) [] m)
      [] Φ

Theseus.Library.RefArray.Caller.Request.names {d : Library.RefArray.Template} {g : Library.RefArray.Caller.File}
  {mid : List Bool} {choice : Bool} (r : Library.RefArray.Caller.Request d g mid choice) :
  g.lhs ≠ g.rhs ∧ g.lhs ≠ g.array ∧ g.rhs ≠ g.array ∧ g.array ≠ g.obj

Theseus.Library.RefArray.Caller.map_pattern {α : Type} (x y : α) (mid : List Bool) :
  List.map (Library.RefArray.Caller.pick x y) (Library.RefArray.Caller.pattern mid) =
    Library.RefArray.ends x (List.map (Library.RefArray.Caller.pick x y) mid) y

Theseus.Library.RefArray.Caller.Request.atIndex {α : Type} {d : Library.RefArray.Template}
  {g : Library.RefArray.Caller.File} {mid : List Bool} {choice : Bool}
  (r : Library.RefArray.Caller.Request d g mid choice) (x y : α) :
  (Library.RefArray.Caller.swapped g.tail.calls x (List.map (Library.RefArray.Caller.pick x y) mid) y)[g.tail.j]? =
    some (Library.RefArray.Caller.pick x y choice)

Theseus.Library.RefArray.Caller.Pair.select {α : Type} {f : Library.RefArray.Local} {g : Library.RefArray.Caller.File}
  {E : Library.RefArray.Element α} {x y : α} (pair : Library.RefArray.Caller.Pair f E g x y) (i : Bool) :
  Library.RefArray.Caller.lender f E (Library.RefArray.Caller.pick g.lhs g.rhs i) (Library.RefArray.Caller.pick x y i)

Theseus.Library.RefArray.Caller.Pair.clauses {α : Type} {p : Program} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {g : Library.RefArray.Caller.File} {E : Library.RefArray.Element α} {x y : α}
  (pair : Library.RefArray.Caller.Pair f E g x y) (plain : arrayType d.type = false) (mid : List Bool) :
  Logic.Indexed.Automatic.Pointers.Clauses p f.data (g.items d (g.ids mid))
    (List.map E.loc (Library.RefArray.ends x (List.map (Library.RefArray.Caller.pick x y) mid) y))

Theseus.Library.RefArray.Caller.Pair.initial {α : Type} {p : Program} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {g : Library.RefArray.Caller.File} {E : Library.RefArray.Element α}
  {V : Library.RefArray.View α} {x y : α} {mid : List Bool} {choice : Bool}
  (pair : Library.RefArray.Caller.Pair f E g x y) (spec : Library.RefArray.Spec p d V E)
  (req : Library.RefArray.Caller.Request d g mid choice) :
  Library.RefArray.Initial p f d E (Library.RefArray.ends x (List.map (Library.RefArray.Caller.pick x y) mid) y)
    (g.items d (g.ids mid))

Theseus.Library.RefArray.Caller.Request.fits {d : Library.RefArray.Template} {g : Library.RefArray.Caller.File}
  {mid : List Bool} {choice : Bool} (req : Library.RefArray.Caller.Request d g mid choice) : Logic.Fits ↑g.tail.j

Theseus.Library.RefArray.Caller.Pair.run {α : Type} {p : Program} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {g : Library.RefArray.Caller.File} {E : Library.RefArray.Element α}
  {V : Library.RefArray.View α} {x y : α} {mid : List Bool} {choice : Bool} {γ : Iris.GName} {Φ : Logic.Post}
  (pair : Library.RefArray.Caller.Pair f E g x y) (spec : Library.RefArray.Spec p d V E)
  (setup : Library.RefArray.Setup p d V E) (req : Library.RefArray.Caller.Request d g mid choice)
  (done : Library.RefArray.Caller.Exit p f d g.tail.cost (E.value (Library.RefArray.Caller.pick x y choice)))
  (last : Library.RefArray.Caller.endProof p (E.value (Library.RefArray.Caller.pick x y choice)) Φ) :
  Logic.Indexed.heap γ f.data.before ⊢ Logic.wp p (State.live (g.code d mid E.via) [] f.data.before) [] Φ

Theseus.Library.RefArray.Caller.Complete.verified {p : Program} {answer : Int}
  (run : Library.RefArray.Caller.Complete p answer) : Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.RefArray.Caller.close {α : Type} {p : Program} {m : Memory} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {xs ys : List α} {z : α}
  {es : List Expr} {γ : Iris.GName} {Φ : Logic.Post} {n : Nat} (setup : Library.RefArray.Setup p d V E)
  (init : Library.RefArray.Initial p f d E xs es) (earlier : f.Earlier)
  (change : Logic.Indexed.Changes (f.after d (Library.RefArray.storage d E xs)) m n (f.site d).writes)
  (length : ys.length = d.capacity) (done : Library.RefArray.Caller.Exit p f d n (E.value z))
  (last : Library.RefArray.Caller.endProof p (E.value z) Φ) :
  Logic.Indexed.heap γ m ∗ V.own γ (f.site d) E ys ∗ Library.RefArray.Local.receipt γ f d ⊢
    Logic.wp p (State.live (Instr.leave :: Library.RefArray.Caller.ending) [Value.num (E.value z)] m) [] Φ

Theseus.Library.RefArray.Caller.execute {α : Type} {p : Program} {d : Library.RefArray.Template}
  {f : Library.RefArray.Local} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {xs : List α} {x y z : α}
  {es : List Expr} {γ : Iris.GName} {Φ : Logic.Post} {t : Library.RefArray.Caller.Tail} {arr loc useAt : String}
  (spec : Library.RefArray.Spec p d V E) (setup : Library.RefArray.Setup p d V E)
  (init : Library.RefArray.Initial p f d E (Library.RefArray.ends x xs y) es) (earlier : f.Earlier)
  (idx : (Library.RefArray.Caller.swapped t.calls x xs y)[t.j]? = some z) (fits : Logic.Fits ↑t.j)
  (room : f.extent + 3 + t.cost ≤ 2 ^ 31) (done : Library.RefArray.Caller.Exit p f d t.cost (E.value z))
  (last : Library.RefArray.Caller.endProof p (E.value z) Φ) :
  Logic.Indexed.heap γ f.data.before ⊢
    Logic.wp p (State.live (Library.RefArray.Caller.script f d arr loc useAt es t E.via) [] f.data.before) [] Φ

Theseus.Library.RefArray.Caller.complete {α : Type} {p : Program} {d : Library.RefArray.Template}
  {g : Library.RefArray.Caller.File} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {mid : List Bool}
  {choice : Bool} {pre : List Stmt} {a b : Int} (entry : Library.RefArray.Caller.Entry p d g E mid pre)
  (req : Library.RefArray.Caller.Request d g mid choice) (prep : Library.RefArray.Caller.Prepared p d g E pre a b)
  (spec : Library.RefArray.Spec p d V E) (setup : Library.RefArray.Setup p d V E) :
  Library.RefArray.Caller.Complete p (Library.RefArray.Caller.pick a b choice)

Theseus.Library.RefArray.Caller.verify {α : Type} {p : Program} {d : Library.RefArray.Template}
  {g : Library.RefArray.Caller.File} {E : Library.RefArray.Element α} {V : Library.RefArray.View α} {mid : List Bool}
  {choice : Bool} {pre : List Stmt} {a b : Int} (entry : Library.RefArray.Caller.Entry p d g E mid pre)
  (req : Library.RefArray.Caller.Request d g mid choice) (prep : Library.RefArray.Caller.Prepared p d g E pre a b)
  (spec : Library.RefArray.Spec p d V E) (setup : Library.RefArray.Setup p d V E) :
  Logic.VerifiedMain p (fun x => x = Library.RefArray.Caller.pick a b choice) fun x => False

Theseus.Library.RefArray.Caller.Numbers.bounds {g : Library.RefArray.Caller.File} {a b : Int} :
  (Library.RefArray.Caller.Numbers.left g).blocks.size < (Library.RefArray.Caller.Numbers.right g a).blocks.size ∧
    (Library.RefArray.Caller.Numbers.right g a).blocks.size < (Library.RefArray.Caller.Numbers.localAt g a b).extent

Theseus.Library.RefArray.Caller.Numbers.earlier {g : Library.RefArray.Caller.File} {a b : Int} :
  (Library.RefArray.Caller.Numbers.localAt g a b).Earlier

Theseus.Library.RefArray.Caller.Numbers.left_slot {g : Library.RefArray.Caller.File} {a b : Int} :
  Library.RefArray.Number.live (Library.RefArray.Caller.Numbers.localAt g a b).data.before
    { loc := (Library.RefArray.Caller.Numbers.left g).addr, generation := 0, value := a }

Theseus.Library.RefArray.Caller.Numbers.right_slot {g : Library.RefArray.Caller.File} {a b : Int} :
  Library.RefArray.Number.live (Library.RefArray.Caller.Numbers.localAt g a b).data.before
    { loc := (Library.RefArray.Caller.Numbers.right g a).addr, generation := 0, value := b }

Theseus.Library.RefArray.Caller.Numbers.pair {g : Library.RefArray.Caller.File} {a b : Int}
  {d : Library.RefArray.Template} {mid : List Bool} {choice : Bool}
  (req : Library.RefArray.Caller.Request d g mid choice) (room : 6 + g.tail.cost ≤ 2 ^ 31) :
  Library.RefArray.Caller.Pair (Library.RefArray.Caller.Numbers.localAt g a b) Library.RefArray.integers g
    { loc := (Library.RefArray.Caller.Numbers.left g).addr, generation := 0, value := a }
    { loc := (Library.RefArray.Caller.Numbers.right g a).addr, generation := 0, value := b }

Theseus.Library.RefArray.Caller.Numbers.start {g : Library.RefArray.Caller.File} {a b : Int} {p : Program}
  (ha : Logic.Fits a) (hb : Logic.Fits b) (k : Code) :
  Logic.To p (State.live (List.map Instr.exec (Library.RefArray.Caller.Numbers.pre g a b) ++ k) [] { }.enter)
    (State.live k [] (Library.RefArray.Caller.Numbers.localAt g a b).data.before)

Theseus.Library.RefArray.Caller.Numbers.expire {g : Library.RefArray.Caller.File} {a b : Int}
  {d : Library.RefArray.Template} {c : Block} {n : Nat} (simple : Library.ScalarExit.SimpleAs c d.ptr) :
  ((Library.RefArray.Caller.Numbers.localAt g a b).released d c n).leave =
    { blocks := Logic.Object.holes { }.blocks (n + 5) }

Theseus.Library.RefArray.Caller.Numbers.exit {g : Library.RefArray.Caller.File} {a b : Int}
  {d : Library.RefArray.Template} {p : Program} (n : Nat) (answer : Int) :
  Library.RefArray.Caller.Exit p (Library.RefArray.Caller.Numbers.localAt g a b) d n answer

Theseus.Library.RefArray.Caller.Numbers.prepared {g : Library.RefArray.Caller.File} {a b : Int}
  {d : Library.RefArray.Template} {mid : List Bool} {choice : Bool} {p : Program}
  (req : Library.RefArray.Caller.Request d g mid choice) (ha : Logic.Fits a) (hb : Logic.Fits b)
  (room : 6 + g.tail.cost ≤ 2 ^ 31) :
  Library.RefArray.Caller.Prepared p d g Library.RefArray.integers (Library.RefArray.Caller.Numbers.pre g a b) a b

Theseus.Library.RefArray.Caller.Numbers.verify {g : Library.RefArray.Caller.File} {a b : Int}
  {d : Library.RefArray.Template} {mid : List Bool} {choice : Bool} {p : Program}
  {V : Library.RefArray.View Library.RefArray.Number}
  (entry :
    Library.RefArray.Caller.Entry p d g Library.RefArray.integers mid (Library.RefArray.Caller.Numbers.pre g a b))
  (req : Library.RefArray.Caller.Request d g mid choice) (ha : Logic.Fits a) (hb : Logic.Fits b)
  (room : 6 + g.tail.cost ≤ 2 ^ 31) (spec : Library.RefArray.Spec p d V Library.RefArray.integers)
  (setup : Library.RefArray.Setup p d V Library.RefArray.integers) :
  Logic.VerifiedMain p (fun x => x = Library.RefArray.Caller.pick a b choice) fun x => False

Theseus.Library.RefArray.numberRequest :
  Library.RefArray.Caller.Request Library.RefArray.Selection.int2.template Library.RefArray.numberFile [] true

Theseus.Library.RefArray.numberEntry :
  Library.RefArray.Caller.Entry Library.RefArray.numbers Library.RefArray.Selection.int2.template
    Library.RefArray.numberFile Library.RefArray.integers []
    (Library.RefArray.Caller.Numbers.pre Library.RefArray.numberFile 7 42)

Theseus.Library.RefArray.verifiedNumbers : Logic.VerifiedMain Library.RefArray.numbers (fun x => x = 42) fun x => False

Theseus.Library.RefArray.safeNumbers : Logic.NormalResult Library.RefArray.numbers 42

Theseus.Library.RefArray.Caller.Objects.start {g : Library.RefArray.Caller.File}
  {l : Library.RefArray.Caller.Objects.Locations} {a b : Int} {p : Program}
  (link : Header.Linked Library.Mini.library p) (req : Library.RefArray.Caller.Objects.Conditions g l a b) :
  ∃ f x y,
    x.value = a ∧
      y.value = b ∧
        Library.RefArray.Caller.Objects.Context g (Library.RefArray.Caller.Objects.resource l) f x y ∧
          ∀ (k : List Instr),
            Logic.To p
              (State.live (List.map Instr.exec (Library.RefArray.Caller.Objects.pre g l a b) ++ k) [] { }.enter)
              (State.live k [] f.data.before)

Theseus.Library.RefArray.Caller.Objects.active {q : Library.Mini.Plan} {x : Library.Mini.Item} {m : Memory}
  {id : String} (h : Library.Mini.LocalItem m q x id) : Library.RefArray.Active q m x

Theseus.Library.RefArray.Caller.Objects.Context.earlier {g : Library.RefArray.Caller.File} {q : Library.Mini.Plan}
  {f : Library.RefArray.Local} {x y : Library.Mini.Item} (h : Library.RefArray.Caller.Objects.Context g q f x y) :
  f.Earlier

Theseus.Library.RefArray.Caller.Objects.Context.pair {g : Library.RefArray.Caller.File} {q : Library.Mini.Plan}
  {f : Library.RefArray.Local} {x y : Library.Mini.Item} {d : Library.RefArray.Template} {mid : List Bool}
  {choice : Bool} (h : Library.RefArray.Caller.Objects.Context g q f x y)
  (req : Library.RefArray.Caller.Request d g mid choice) :
  Library.RefArray.Caller.Pair f (Library.RefArray.objectsOf q) g x y

Theseus.Library.RefArray.Caller.Objects.Context.cleanup {g : Library.RefArray.Caller.File} {q : Library.Mini.Plan}
  {f : Library.RefArray.Local} {x y : Library.Mini.Item} (h : Library.RefArray.Caller.Objects.Context g q f x y) :
  f.tail Library.RefArray.Caller.ending =
    Instr.destroy "" (Value.loc f.data.addr) :: Library.RefArray.Caller.Objects.teardown q x y

Theseus.Library.RefArray.Caller.Objects.plan_layout (l : Library.RefArray.Caller.Objects.Locations) :
  (Library.RefArray.Caller.Objects.plan l).planScope =
    Library.RefArray.Caller.Objects.planScope (Library.RefArray.Caller.Objects.resource l)

Theseus.Library.RefArray.Caller.Objects.first_layout {g : Library.RefArray.Caller.File} {q : Library.Mini.Plan}
  {a : Int} {m : Memory} (lt : q.root < m.blocks.size) :
  (Library.RefArray.Caller.Objects.first g q m).trackedScope =
    Library.RefArray.Caller.Objects.oneScope g q ((Library.RefArray.Caller.Objects.first g q m).item a)

Theseus.Library.RefArray.Caller.Objects.second_layout {g : Library.RefArray.Caller.File} {q : Library.Mini.Plan}
  {x : Library.Mini.Item} {b : Int} {m : Memory} (lt : q.root < x.root) (le : x.root < m.blocks.size) :
  (Library.RefArray.Caller.Objects.second g q x m).trackedScope =
    Library.RefArray.Caller.Objects.scope g q x ((Library.RefArray.Caller.Objects.second g q x m).item b)

Theseus.Library.RefArray.Caller.Objects.cover_plan {l : Library.RefArray.Caller.Objects.Locations} {m : Memory}
  {j : Nat} {c : Block}
  (h :
    Library.Mini.LocalEffect (Library.RefArray.Caller.Objects.plan l) m
      (Library.RefArray.Caller.Objects.plan l).planScope)
  (live : m.blocks[j]? = some (some c)) : (Library.RefArray.Caller.Objects.resource l).owns j

Theseus.Library.RefArray.Caller.Objects.cover_local {a : Int} {m : Memory} {j : Nat} {c : Block}
  {obj : Library.Mini.Fresh} (h : Library.Mini.LocalEffect obj m obj.trackedScope)
  (live : m.blocks[j]? = some (some c)) : (obj.item a).owns j ∨ obj.bs[j]? = some (some c)

Theseus.Library.RefArray.Caller.Objects.Context.unwind {g : Library.RefArray.Caller.File} {p : Program}
  {f : Library.RefArray.Local} {q : Library.Mini.Plan} {x y : Library.Mini.Item} {d : Library.RefArray.Template}
  (h : Library.RefArray.Caller.Objects.Context g q f x y) (link : Header.Linked Library.Mini.library p) {c : Block}
  (simple : Library.ScalarExit.SimpleAs c d.ptr) (answer : Int) :
  ∃ out,
    Logic.Segment p (State.live (f.tail Library.RefArray.Caller.ending) [Value.num answer] (f.released d c g.tail.cost))
        (State.live Library.RefArray.Caller.ending [Value.num answer] out)
        [RollbackTrace.Event.entered { addr := y.loc, generation := 0, dtor := Library.Mini.trackedDtorName },
          RollbackTrace.Event.entered { addr := x.loc, generation := 0, dtor := Library.Mini.trackedDtorName }] ∧
      out.scopes = [{ }] ∧ Library.RefArray.Caller.reclaimed out

Theseus.Library.RefArray.Caller.Objects.Context.finish {g : Library.RefArray.Caller.File} {p : Program}
  {f : Library.RefArray.Local} {q : Library.Mini.Plan} {x y : Library.Mini.Item} {d : Library.RefArray.Template}
  (h : Library.RefArray.Caller.Objects.Context g q f x y) (link : Header.Linked Library.Mini.library p) (answer : Int) :
  Library.RefArray.Caller.Exit p f d g.tail.cost answer

Theseus.Library.RefArray.Caller.Objects.prepared {g : Library.RefArray.Caller.File}
  {l : Library.RefArray.Caller.Objects.Locations} {a b : Int} {p : Program} {d : Library.RefArray.Template}
  {mid : List Bool} {choice : Bool} (link : Header.Linked Library.Mini.library p)
  (conditions : Library.RefArray.Caller.Objects.Conditions g l a b)
  (req : Library.RefArray.Caller.Request d g mid choice) :
  Library.RefArray.Caller.Prepared p d g (Library.RefArray.objectsOf (Library.RefArray.Caller.Objects.resource l))
    (Library.RefArray.Caller.Objects.pre g l a b) a b

Theseus.Library.RefArray.Caller.Objects.verify {g : Library.RefArray.Caller.File}
  {l : Library.RefArray.Caller.Objects.Locations} {a b : Int} {p : Program} {d : Library.RefArray.Template}
  {mid : List Bool} {choice : Bool} {V : Library.RefArray.View Library.Mini.Item}
  (entry :
    Library.RefArray.Caller.Entry p d g (Library.RefArray.objectsOf (Library.RefArray.Caller.Objects.resource l)) mid
      (Library.RefArray.Caller.Objects.pre g l a b))
  (req : Library.RefArray.Caller.Request d g mid choice) (link : Header.Linked Library.Mini.library p)
  (conditions : Library.RefArray.Caller.Objects.Conditions g l a b)
  (spec : Library.RefArray.Spec p d V (Library.RefArray.objectsOf (Library.RefArray.Caller.Objects.resource l)))
  (setup : Library.RefArray.Setup p d V (Library.RefArray.objectsOf (Library.RefArray.Caller.Objects.resource l))) :
  Logic.VerifiedMain p (fun x => x = Library.RefArray.Caller.pick a b choice) fun x => False

Theseus.Library.RefArray.objectRequest :
  Library.RefArray.Caller.Request Library.RefArray.Selection.tracked4.template Library.RefArray.objectFile [false, true]
    true

Theseus.Library.RefArray.objectConditions :
  Library.RefArray.Caller.Objects.Conditions Library.RefArray.objectFile Library.RefArray.objectLocations 7 20

Theseus.Library.RefArray.objectEntry :
  Library.RefArray.Caller.Entry Library.RefArray.objects Library.RefArray.Selection.tracked4.template
    Library.RefArray.objectFile
    (Library.RefArray.objectsOf (Library.RefArray.Caller.Objects.resource Library.RefArray.objectLocations))
    [false, true]
    (Library.RefArray.Caller.Objects.pre Library.RefArray.objectFile Library.RefArray.objectLocations 7 20)

Theseus.Library.RefArray.verifiedObjects : Logic.VerifiedMain Library.RefArray.objects (fun x => x = 20) fun x => False

Theseus.Library.RefArray.safeObjects : Logic.NormalResult Library.RefArray.objects 20

Theseus.Library.RefArray.exactNumbers (o : Outcome) : OutcomeOf Library.RefArray.numbers o ↔ o = Outcome.normal 42

Theseus.Library.RefArray.exactObjects (o : Outcome) : OutcomeOf Library.RefArray.objects o ↔ o = Outcome.normal 20

Theseus.Library.RefArray.reject_unchanged_numbers :
  ¬Logic.VerifiedMain Library.RefArray.numbers (fun x => x = 7) fun x => False

Theseus.Library.RefArray.reject_unchanged_objects :
  ¬Logic.VerifiedMain Library.RefArray.objects (fun x => x = 7) fun x => False
```

## Ring endpoints and history

```lean
Theseus.Library.Ring.IteratorResult.fresh {f : Library.Ring.IteratorResult} {j : Nat} (owned : f.owns j) :
  Array.size f.bs ≤ j

Theseus.Library.Ring.IteratorResult.restored {f : Library.Ring.IteratorResult} {initial m out : Memory} {cost : Nat}
  (made : f.Constructed initial) (change : Logic.Indexed.Changes initial m cost f.owns) (gone : f.Destroyed m out) :
  out.blocks = Logic.Object.holes f.bs (f.dest.cost + cost)

Theseus.Library.Ring.IteratorResult.expire {f : Library.Ring.IteratorResult} {initial m out : Memory} {cost : Nat}
  (made : f.Constructed initial) (change : Logic.Indexed.Changes initial m cost f.owns) (gone : f.Destroyed m out) :
  out.leave = Library.Method.padded f.before (f.dest.cost + cost)

Theseus.Library.Ring.IteratorResult.actions {f : Library.Ring.IteratorResult} {m : Memory}
  (scope : m.scopes = f.scheduled :: f.rest) (active : ∃ b, m.blocks[f.root]? = some (some b) ∧ b.phase = Phase.live) :
  m.actions = [("", Value.loc f.site.loc)]

Theseus.Library.Ring.IteratorResult.leave {f : Library.Ring.IteratorResult} {m : Memory} {p : Program} {k : Code}
  {vs : Stack} (scope : m.scopes = f.scheduled :: f.rest)
  (active : ∃ b, m.blocks[f.root]? = some (some b) ∧ b.phase = Phase.live) :
  Logic.To p (State.live (Instr.leave :: k) vs m)
    (State.live (Instr.destroy "" (Value.loc f.site.loc) :: Instr.expire :: k) vs m)

Theseus.Library.Ring.End.definition {p : Program} (link : Header.Linked Library.Ring.library p) (e : Library.Ring.End) :
  List.find? (fun x => x.name == e.name) p.funcs = some (Library.Ring.Source.observer e.name Ty.int e.result)

Theseus.Library.Ring.End.cost_eq (e : Library.Ring.End) : e.cost = e.dest.cost + (e.extra + 10) + 1

Theseus.Library.Ring.End.valid {count : Nat} (e : Library.Ring.End) (positive : 0 < count) :
  Library.Ring.End.index count e < count

Theseus.Library.Ring.End.nonzero {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  (r : Library.Ring.Readable s m q b) : m.blocks.size ≠ 0

Theseus.Library.Ring.End.start_cursor {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  (e : Library.Ring.End) (r : Library.Ring.Readable s m q b) :
  have f := e.created m;
  Library.Ring.Cursor f.site (e.made m s.loc q.count) s.loc (Library.Ring.Destination.index q.count e.dest)
    (f.rootBlock Phase.live) (f.indexAt (Library.Ring.Destination.index q.count e.dest) true)

Theseus.Library.Ring.End.moved {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  (e : Library.Ring.End) (r : Library.Ring.Readable s m q b) :
  have f := e.created m;
  Logic.Indexed.Changes (e.made m s.loc q.count) (Library.Ring.End.positioned m s.loc q.count e) e.extra f.owns

Theseus.Library.Ring.End.position {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  (e : Library.Ring.End) (r : Library.Ring.Readable s m q b) :
  have f := e.created m;
  ∃ c,
    Library.Ring.Cursor f.site (Library.Ring.End.positioned m s.loc q.count e) s.loc (Library.Ring.End.index q.count e)
      (f.rootBlock Phase.live) c

Theseus.Library.Ring.End.untouched {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  (e : Library.Ring.End) (r : Library.Ring.Readable s m q b) :
  Library.Ring.Readable s (Library.Ring.End.positioned m s.loc q.count e) q b

Theseus.Library.Ring.End.size (e : Library.Ring.End) (m : Memory) (a : Addr) (n : Nat) :
  (Library.Ring.End.positioned m a n e).blocks.size = m.blocks.size + e.dest.cost + e.extra

Theseus.Library.Ring.End.body_size (s : Library.Ring.Site) (m : Memory) :
  (Library.Ring.End.body s m).blocks.size = m.blocks.size + 1

Theseus.Library.Ring.End.self {p : Program} {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {m : Memory} (r : Library.Ring.Readable s m q b) (site : String) :
  have mid := (Library.Ring.End.body s m).enter;
  Logic.Eval p (Library.Ring.Source.address site) mid (Value.ptr s.loc) mid

Theseus.Library.Ring.End.temp_eval {p : Program} {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {m : Memory} {k : Code} {vs : Stack} (e : Library.Ring.End) (link : Header.Linked Library.Ring.library p)
  (r : Library.Ring.Readable s m q b) (phase : Logic.Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2 ^ 31) :
  have mid := Library.Ring.End.body s m;
  have f := e.created mid;
  Logic.To p (State.live (Instr.eval e.temp :: k) vs mid.enter)
    (State.live k (Value.loc f.site.loc :: vs) (e.made mid s.loc q.count))

Theseus.Library.Ring.End.operand_eval {p : Program} {b : Block} {s : Library.Ring.Site}
  {q : Library.Circular.Buffer Int} {m : Memory} {k : Code} {vs : Stack} (e : Library.Ring.End)
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Readable s m q b) (positive : 0 < q.count)
  (limit : q.count ≤ 2 ^ 32) (phase : Logic.Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2 ^ 31) :
  have mid := Library.Ring.End.body s m;
  have f := e.created mid;
  Logic.To p (State.live (Instr.eval e.operand :: k) vs mid.enter)
    (State.live k (Value.loc f.site.loc :: vs) (Library.Ring.End.positioned mid s.loc q.count e))

Theseus.Library.Ring.End.receiver_eval {p : Program} {b : Block} {s : Library.Ring.Site}
  {q : Library.Circular.Buffer Int} {m : Memory} {k : Code} {vs : Stack} (e : Library.Ring.End)
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Readable s m q b) (positive : 0 < q.count)
  (limit : q.count ≤ 2 ^ 32) (phase : Logic.Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2 ^ 31) :
  have mid := Library.Ring.End.body s m;
  have f := e.created mid;
  Logic.To p (State.live (Instr.eval e.receiver :: k) vs mid.enter)
    (State.live k (Value.ptr f.site.loc :: vs) (Library.Ring.End.positioned mid s.loc q.count e))

Theseus.Library.Ring.End.cleanup {p : Program} {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {m : Memory} {k : Code} {vs : Stack} (e : Library.Ring.End) (r : Library.Ring.Readable s m q b) :
  have out := Library.Method.padded (Library.Ring.End.positioned m s.loc q.count e) 10;
  Logic.To p (State.live (Instr.leave :: k) vs out) (State.live k vs (Library.Method.padded m e.middle))

Theseus.Library.Ring.End.call_eval {p : Program} {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {m : Memory} {k : Code} {vs : Stack} (e : Library.Ring.End) (link : Header.Linked Library.Ring.library p)
  (r : Library.Ring.Readable s m q b) (head : q.head < q.capacity) (bound : q.count ≤ q.capacity)
  (positive : 0 < q.count) (limit : q.capacity ≤ 2 ^ 32) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + e.cost ≤ 2 ^ 31) :
  have mid := Library.Ring.End.body s m;
  Logic.Segment p (State.live (Instr.eval e.call :: Instr.leave :: k) vs mid.enter)
    (State.live k (Value.loc (e.reference s q) :: vs) (Library.Method.padded mid e.middle))
    (Library.Ring.End.events m e)

Theseus.Library.Ring.End.invoke {p : Program} {b : Block} {s : Library.Ring.Site} {q : Library.Circular.Buffer Int}
  {m : Memory} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} (e : Library.Ring.End)
  (link : Header.Linked Library.Ring.library p) (r : Library.Ring.Readable s m q b) (head : q.head < q.capacity)
  (bound : q.count ≤ q.capacity) (positive : 0 < q.count) (limit : q.capacity ≤ 2 ^ 32)
  (hd : gather order stack = ([Value.ptr s.loc], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + e.cost ≤ 2 ^ 31) :
  Logic.Segment p (State.live (Instr.invoke i e.name order :: k) stack m)
    (State.live k (Value.loc (e.reference s q) :: vs) (Library.Method.padded m e.cost)) (Library.Ring.End.events m e)

Theseus.Library.Ring.end_spec {p : Program} (link : Header.Linked Library.Ring.library p) (side : Library.Ring.End) :
  Library.Ring.BorrowEnd p Library.Ring.concrete side

Theseus.Library.Ring.api {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.API p Library.Ring.concrete Library.Ring.attached Library.Ring.iterator
    Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.windowAPI :
  Library.Ring.API Library.Ring.window Library.Ring.concrete Library.Ring.attached Library.Ring.iterator
    Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.weightedAPI :
  Library.Ring.API Library.Ring.weighted Library.Ring.concrete Library.Ring.attached Library.Ring.iterator
    Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.no_empty_loan (e : Library.Ring.End) (x : Int) : [][Library.Ring.End.index 0 e]? ≠ some x

Theseus.Library.Ring.endpoints_window :
  have xs := [20, 30, 40];
  xs[Library.Ring.End.index xs.length Library.Ring.End.front]? = some 20 ∧
    xs[Library.Ring.End.index xs.length Library.Ring.End.back]? = some 40 ∧
      xs[Library.Ring.End.index xs.length Library.Ring.End.back]? ≠ some 30

Theseus.Library.Ring.Client.Context.pending {n : Nat} {m : Memory} (ctx : Library.Ring.Client.Context n m) :
  Library.Ring.Client.Pending n m

Theseus.Library.Ring.Client.Pending.cleaned {n : Nat} {m out : Memory} (h : Library.Ring.Client.Pending n m)
  (gone : Library.Ring.Destroyed (Library.Ring.Client.fresh n) m out) :
  Library.Reverse.Client.Footprint (Library.Ring.Client.survivors out) [1]

Theseus.Library.Ring.Client.Pending.leave {n : Nat} {m out : Memory} (h : Library.Ring.Client.Pending n m)
  (gone : Library.Ring.Destroyed (Library.Ring.Client.fresh n) m out) :
  out.leave = (Library.Ring.Client.survivors out).leave

Theseus.Library.Ring.Client.sweep {p : Program} {n : Nat} {m out : Memory} {γ : Iris.GName} {cells : List Int}
  {answer : Int} {hist : Logic.Word} (h : Library.Ring.Client.Pending n m)
  (gone : Library.Ring.Destroyed (Library.Ring.Client.fresh n) m out) (size : cells.length = n) :
  Logic.Indexed.heap γ out ∗
      Logic.Indexed.slice γ (Library.Ring.Client.fresh n).base 0 cells ∗ Logic.Indexed.owner γ 1 Storage.auto Ty.int n ⊢
    Logic.wp p (State.live Library.Ring.Client.expiry [Value.num answer] out) hist (Library.Ring.Client.post answer)

Theseus.Library.Ring.Client.destroy {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {m : Memory} {γ : Iris.GName} {xs : List Int} {answer : Int} {hist : Logic.Word} (api : Library.Ring.Spec p V A)
  (h : Library.Ring.Client.Pending n m) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n xs ⊢
    Logic.wp p (State.live Library.Ring.Client.destroyCode [Value.num answer] m) hist (Library.Ring.Client.post answer)

Theseus.Library.Ring.Client.finish {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {m : Memory} {γ : Iris.GName} {xs : List Int} {answer : Int} {hist : Logic.Word} (api : Library.Ring.Spec p V A)
  (ctx : Library.Ring.Client.Context n m) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n xs ⊢
    Logic.wp p (State.live Library.Ring.Client.returning [Value.num answer] m) hist (Library.Ring.Client.post answer)

Theseus.Library.Ring.Client.finalPop {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {m : Memory} {γ : Iris.GName} {answer : Int} {xs : List Int} (api : Library.Ring.Spec p V A)
  (ctx : Library.Ring.Client.Context n m) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) (room : m.blocks.size + 12 ≤ 2 ^ 31) (file : String)
  (line : Nat) (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n (answer :: xs) ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest [Library.Ring.Client.returnOldest file line]) [] m) hist
      (Library.Ring.Client.post answer)

Theseus.Library.Ring.Client.verifyHistory {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {answer : Int} {file : String} {ts xs : List Int} (api : Library.Ring.Spec p V A) (recover : Library.Ring.Recover V A)
  (entry : Library.Ring.Client.Entry p file n (Library.Ring.Client.history file ts)) (pos : 0 < n) (size : n ≤ 2 ^ 30)
  (fits : ∀ (x : Int), x ∈ ts → Logic.Fits x) (room : 12 + Library.Ring.Client.expense n [] ts + 12 ≤ 2 ^ 31)
  (expected : List.foldl (Library.Ring.Model.window n) [] ts = answer :: xs) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False
```

## Sensor window and live locals

```lean
Theseus.Logic.Indexed.Automatic.Site.reserveInt {s : Logic.Indexed.Automatic.Site} (room : s.blocks.size < 2 ^ 31) :
  s.before.reserveLocal { id := s.id, ty := Ty.int } = Except.ok (s.waiting, s.addr)

Theseus.Logic.Indexed.Automatic.Site.installed_prior (s : Logic.Indexed.Automatic.Site) (b : Block) (j : Nat)
  (lt : j < s.blocks.size) : (s.install b).blocks[j]? = s.blocks[j]?

Theseus.Logic.Indexed.Automatic.Site.issueReservation {s : Logic.Indexed.Automatic.Site} {γ : Iris.GName}
  (nz : s.blocks.size ≠ 0) (rt : s.waiting.constantFloor = none) :
  Logic.Indexed.heap γ s.before ⊢ |==> (Logic.Indexed.heap γ s.waiting ∗ s.reservation γ)

Theseus.Logic.Indexed.Automatic.Site.initReserved {s : Logic.Indexed.Automatic.Site} {γ : Iris.GName} {m : Memory}
  {d : Nat} {W : Nat → Prop} (x : Int) (nz : s.blocks.size ≠ 0) (rt : s.waiting.constantFloor = none)
  (step : Logic.Indexed.Changes s.waiting m d W) :
  ∃ out,
    m.initScalar s.addr (Value.num x) = Except.ok out ∧
      m.SlotFrame out s.addr ∧
        (∃ cells,
            out.blocks[s.blocks.size]? =
              some
                (some
                  (have __src := s.liveInt x;
                  { storage := __src.storage, phase := __src.phase, localDecl := __src.localDecl,
                    owedAt := __src.owedAt, generation := __src.generation, ty := __src.ty, size := __src.size,
                    fill := __src.fill, cells := cells, scalarPrefix := __src.scalarPrefix, variants := __src.variants,
                    fields := __src.fields, position := __src.position, destructor := __src.destructor,
                    recordBytes := __src.recordBytes, elements := __src.elements, pending := __src.pending,
                    arraySite := __src.arraySite, rowSite := __src.rowSite, whole := __src.whole,
                    derivedRoot := __src.derivedRoot, zeroed := __src.zeroed }))) ∧
          (Logic.Indexed.heap γ m ∗ s.reservation γ ⊢
            |==>
              (Logic.Indexed.heap γ out ∗
                Logic.Indexed.owner γ s.blocks.size Storage.auto Ty.int 1 ∗ Logic.Indexed.integer γ s.addr 0 x))

Theseus.Library.Ring.Client.ask {p : Program} {V : Library.Ring.View} {n : Nat} {xs : List Int}
  (api : Library.Ring.Operations p V) (op : Library.Ring.Query) (atCall : String) :
  Library.Ring.Client.Evaluates p V n xs xs (Library.Ring.Client.query atCall "d17" op)
    (Library.Ring.Query.answer n xs.length op) 1

Theseus.Library.Ring.Client.takeFirst {p : Program} {V : Library.Ring.View} {n : Nat} {xs : List Int} {x : Int}
  (api : Library.Ring.Operations p V) (atCall : String) :
  Library.Ring.Client.Evaluates p V n (x :: xs) xs (Library.Ring.Client.pop atCall "d17") (Value.num x) 12

Theseus.Library.Ring.Client.loadLoan {p : Program} {V : Library.Ring.View} {n : Nat} {xs : List Int} {x : Int}
  {γ : Iris.GName} {s : Library.Ring.Site} {d : Addr} {out : Memory} {post : Logic.Post} {hist : Logic.Word} {k : Code}
  {vs : Stack} {R : Logic.Assertion}
  (next : Logic.Indexed.heap γ out ∗ V.own s n γ xs ∗ R ⊢ Logic.wp p (State.live k (Value.num x :: vs) out) hist post)
  (atCall : String) :
  Logic.Indexed.heap γ out ∗ V.loan s n γ xs d x ∗ R ⊢
    Logic.wp p
      (State.live (Instr.cast { ty := Ty.int, cat := Cat.prvalue, atLoc := atCall } "LValueToRValue" :: k)
        (Value.loc d :: vs) out)
      hist post

Theseus.Library.Ring.Client.inspectEnd {p : Program} {V : Library.Ring.View} {n : Nat} {xs : List Int} {x : Int}
  (side : Library.Ring.End) (spec : Library.Ring.BorrowEnd p V side) (atCall : String)
  (h : xs[Library.Ring.End.index xs.length side]? = some x) :
  Library.Ring.Client.Evaluates p V n xs xs (Library.Ring.Client.endValue atCall side) (Value.num x) side.cost

Theseus.Library.Ring.Client.Evaluates.negate {p : Program} {V : Library.Ring.View} {e : Expr} {a n : Nat}
  {xs ys : List Int} (run : Library.Ring.Client.Evaluates p V n xs ys e (Value.num 1) a) (i : Info) :
  Library.Ring.Client.Evaluates p V n xs ys (Expr.unary i "!" false e) (Value.num 0) a

Theseus.Library.Ring.Client.Evaluates.disjoin {p : Program} {V : Library.Ring.View} {e f : Expr} {a b n : Nat}
  {xs ys zs : List Int} (l : Library.Ring.Client.Evaluates p V n xs ys e (Value.num 0) a)
  (r : Library.Ring.Client.Evaluates p V n ys zs f (Value.num 0) b) (i : Info) :
  Library.Ring.Client.Evaluates p V n xs zs (Expr.binary i "||" e f) (Value.num 0) (a + b)

Theseus.Library.Ring.Client.Evaluates.unequal {p : Program} {V : Library.Ring.View} {e f : Expr} {x : Int} {a n : Nat}
  {xs ys : List Int} (l : Library.Ring.Client.Evaluates p V n xs ys e (Value.num x) a)
  (r : ∀ (m : Memory), Logic.Eval p f m (Value.num x) m) (i : Info)
  (ordinary : binaryCode i "!=" e f = [Instr.eval e, Instr.eval f, Instr.binary i "!=" false])
  (flat : callTree? (Expr.binary i "!=" e f) = none) (scalar : Scalar.region? p i "!=" e f = none) :
  Library.Ring.Client.Evaluates p V n xs ys (Expr.binary i "!=" e f) (Value.num 0) a

Theseus.Library.Ring.Client.Evaluates.branch {p : Program} {V : Library.Ring.View} {e : Expr} {a n : Nat}
  {xs ys : List Int} {m : Memory} {γ : Iris.GName} {tail : List Stmt} {R : Logic.Assertion} {hist : Logic.Word}
  {post : Logic.Post} (test : Library.Ring.Client.Evaluates p V n xs ys e (Value.num 0) a)
  (live : V.live (Library.Ring.Client.fresh n).site n m)
  (name : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (room : m.blocks.size + a ≤ 2 ^ 31) (failure : Stmt)
  (next :
    ∀ (out : Memory) (ev : Logic.Word),
      V.live (Library.Ring.Client.fresh n).site n out →
        (Logic.Indexed.Changes m out a fun x => True) →
          Logic.Indexed.heap γ out ∗ V.own (Library.Ring.Client.fresh n).site n γ ys ∗ R ⊢
            Logic.wp p (State.live (Library.Ring.Client.rest tail) [] out) (hist ++ ev) post) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Stmt.branch e failure Stmt.skip :: tail)) [] m) hist post

Theseus.Library.Ring.Client.Context.cover {n : Nat} {m : Memory} (ctx : Library.Ring.Client.Context n m) :
  Library.Ring.Client.Covers n [] m

Theseus.Library.Ring.Client.Covers.after {n cost : Nat} {W : Nat → Prop} {m out : Memory} {ids : List Nat}
  (h : Library.Ring.Client.Covers n ids m) (step : Logic.Indexed.Changes m out cost W) :
  Library.Ring.Client.Covers n ids out

Theseus.Library.Ring.Client.Covers.add {n : Nat} {m out : Memory} {ids : List Nat}
  (h : Library.Ring.Client.Covers n ids m) (size : out.blocks.size = m.blocks.size + 1)
  (same : ∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
  Library.Ring.Client.Covers n (m.blocks.size :: ids) out

Theseus.Library.Ring.Client.Scalar.after {j cost : Nat} {W : Nat → Prop} {m out : Memory}
  (h : Library.Ring.Client.Scalar j m) (step : Logic.Indexed.Changes m out cost W) : Library.Ring.Client.Scalar j out

Theseus.Library.Ring.Client.Scalar.lt {j : Nat} {m : Memory} (h : Library.Ring.Client.Scalar j m) : j < m.blocks.size

Theseus.Library.Ring.Client.Scalar.other {i j : Nat} {m : Memory} (h : Library.Ring.Client.Scalar i m) (diff : i ≠ j) :
  Library.Ring.Client.Scalar i (Library.Dynamic.released m j)

Theseus.Library.Ring.Client.Covers.retire {n j : Nat} {m : Memory} {ids : List Nat}
  (h : Library.Ring.Client.Covers n (j :: ids) m) (s : Library.Ring.Client.Scalar j m) :
  Library.Ring.Client.Covers n ids (Library.Dynamic.released m j)

Theseus.Library.Ring.Client.Covers.pending {n : Nat} {m : Memory} (h : Library.Ring.Client.Covers n [] m)
  (scope :
    ∃ names ids,
      m.scopes = [{ names := names, owned := ids ++ [2, 1], exits := [("", Value.loc { block := 2 })] }, { }] ∧
        ∀ (i : Nat), i ∈ ids → m.blocks[i]? = some none) :
  Library.Ring.Client.Pending n m

Theseus.Library.Ring.Client.keep {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat} {m out : Memory}
  (recover : Library.Ring.Recover V A) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) (same : ∀ (j : Nat), j ≤ 8 → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) :
  A.held (Library.Ring.Client.fresh n) out ∧ V.live (Library.Ring.Client.fresh n).site n out

Theseus.Library.Ring.Client.Scalar.keepRing {V : Library.Ring.View} {A : Library.Ring.Attachment} {n j : Nat}
  {m : Memory} (s : Library.Ring.Client.Scalar j m) (recover : Library.Ring.Recover V A)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m) :
  A.held (Library.Ring.Client.fresh n) (Library.Dynamic.released m j) ∧
    V.live (Library.Ring.Client.fresh n).site n (Library.Dynamic.released m j)

Theseus.Library.Ring.Client.Scalar.release {j : Nat} {m : Memory} {γ : Iris.GName} {x : Int}
  (s : Library.Ring.Client.Scalar j m) (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.ownedInt γ j x ⊢ |==> Logic.Indexed.heap γ (Library.Dynamic.released m j)

Theseus.Library.Ring.Client.Scalar.leave {p : Program} {j : Nat} {m : Memory} {k : Code} {vs : Stack}
  (s : Library.Ring.Client.Scalar j m) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc { block := j }) :: k) vs m)
    (State.live k vs (Library.Dynamic.released m j))

Theseus.Library.Ring.Client.localActions {A : Library.Ring.Attachment} {n : Nat} {m : Memory} {ids : List Nat}
  {names : List (String × Addr)}
  (listing : m.scopes = [{ names := names, owned := ids ++ [2, 1], exits := [("", Value.loc { block := 2 })] }, { }])
  (held : A.held (Library.Ring.Client.fresh n) m) (all : ∀ (j : Nat), j ∈ ids → Library.Ring.Client.Scalar j m) :
  m.actions = Library.Ring.Client.preceding ids

Theseus.Library.Ring.Client.localLeave {p : Program} {m : Memory} {ids : List Nat}
  (actions : m.actions = Library.Ring.Client.preceding ids) (x : Int) :
  Logic.To p (State.live Library.Ring.Client.returning [Value.num x] m)
    (State.live (Library.Ring.Client.destroyAll ids) [Value.num x] m)

Theseus.Library.Ring.Client.returnValue {p : Program} {j : Nat} {m : Memory} {id : String} {x : Int} {b : Block}
  (name : m.lookup id = Except.ok (Value.loc { block := j }))
  (slot : Logic.Indexed.Slot m { block := j } b 0 Ty.int Phase.live (Value.num x)) (pos : String) :
  Logic.To p (State.live (Library.Ring.Client.rest [Library.Ring.Client.localReturn pos id]) [] m)
    (State.live Library.Ring.Client.returning [Value.num x] m)

Theseus.Library.Ring.Client.Window.checkCounts {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (f : String) (line call arg : Nat) (first second : Library.Ring.Query) (xs : List Int)
  (ok₁ : Library.Ring.Query.answer 3 xs.length first = Value.num 1)
  (ok₂ : Library.Ring.Query.answer 3 xs.length second = Value.num 3) :
  Library.Ring.Client.Evaluates p V 3 xs xs (Library.Ring.Client.Window.counts f line call arg first second)
    (Value.num 0) (1 + 1)

Theseus.Library.Ring.Client.Window.checkEnds {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} (api : Library.Ring.API p V A I L)
  (f : String) :
  Library.Ring.Client.Evaluates p V 3 [20, 30, 40] [20, 30, 40] (Library.Ring.Client.Window.endpoints f) (Value.num 0)
    (18 + 20)

Theseus.Library.Ring.Client.Window.checkRest {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (f : String) :
  Library.Ring.Client.Evaluates p V 3 [30, 40] [] (Library.Ring.Client.Window.removeRest f) (Value.num 0) (12 + 12)

Theseus.Library.Ring.Client.Window.checkEmpty {p : Program} {V : Library.Ring.View} (api : Library.Ring.Operations p V)
  (f : String) : Library.Ring.Client.Evaluates p V 3 [] [] (Library.Ring.Client.Window.emptied f) (Value.num 0) 1

Theseus.Library.Ring.Client.Window.finish {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {γ : Iris.GName} {f : String} {n j : Nat} {x : Int} {xs : List Int} (api : Library.Ring.Spec p V A)
  (recover : Library.Ring.Recover V A) (saved : Library.Ring.Client.Window.Saved n j m)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh n).site n γ xs ∗
        Logic.Indexed.owner γ 1 Storage.auto Ty.int n ∗ Library.Ring.Client.ownedInt γ j x ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest [Library.Ring.Client.Window.last f]) [] m) hist
      (Library.Ring.Client.post x)

Theseus.Library.Ring.Client.Window.remaining {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {γ : Iris.GName} {f : String} {j : Nat} (api : Library.Ring.Spec p V A)
  (recover : Library.Ring.Recover V A) (saved : Library.Ring.Client.Window.Saved 3 j m)
  (held : A.held (Library.Ring.Client.fresh 3) m) (live : V.live (Library.Ring.Client.fresh 3).site 3 m)
  (room : m.blocks.size + 25 ≤ 2 ^ 31) (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh 3).site 3 γ [30, 40] ∗
        Logic.Indexed.owner γ 1 Storage.auto Ty.int 3 ∗ Library.Ring.Client.ownedInt γ j 20 ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Window.afterStore f)) [] m) hist
      (Library.Ring.Client.post 20)

Theseus.Library.Ring.Client.Window.inspect {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {γ : Iris.GName} {f : String}
  (api : Library.Ring.API p V A I L) (recover : Library.Ring.Recover V A) (ctx : Library.Ring.Client.Context 3 m)
  (held : A.held (Library.Ring.Client.fresh 3) m) (live : V.live (Library.Ring.Client.fresh 3).site 3 m)
  (room : m.blocks.size + 78 ≤ 2 ^ 31) (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ 3 [20, 30, 40] ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Window.afterPush f)) [] m) hist
      (Library.Ring.Client.post 20)

Theseus.Library.Ring.Client.Window.Saved.receiver {n j : Nat} {m : Memory}
  (saved : Library.Ring.Client.Window.Saved n j m) :
  m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc)

Theseus.Library.Ring.Client.Window.Saved.after {n j cost : Nat} {W : Nat → Prop} {m out : Memory}
  (saved : Library.Ring.Client.Window.Saved n j m) (step : Logic.Indexed.Changes m out cost W) :
  Library.Ring.Client.Window.Saved n j out

Theseus.Library.Ring.Client.Window.save {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment} {n : Nat}
  {m : Memory} {γ : Iris.GName} {x : Int} {xs : List Int} (api : Library.Ring.Operations p V)
  (recover : Library.Ring.Recover V A) (ctx : Library.Ring.Client.Context n m)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (room : m.blocks.size + 13 ≤ 2 ^ 31) (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Logic.Post)
  (next :
    ∀ (mid : Memory) (h : Logic.Word),
      Library.Ring.Client.Window.Saved n m.blocks.size mid →
        A.held (Library.Ring.Client.fresh n) mid →
          V.live (Library.Ring.Client.fresh n).site n mid →
            mid.blocks.size = m.blocks.size + 13 →
              Logic.Indexed.heap γ mid ∗
                  V.own (Library.Ring.Client.fresh n).site n γ xs ∗
                    Logic.Indexed.owner γ 1 Storage.auto Ty.int n ∗ Library.Ring.Client.ownedInt γ m.blocks.size x ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest tail) [] mid) h Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n (x :: xs) ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Window.store f :: tail)) [] m) hist Φ

Theseus.Library.Ring.Client.verifyWindow {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {f : String} (api : Library.Ring.API p V A I L)
  (recover : Library.Ring.Recover V A) (entry : Library.Ring.Client.Entry p f 3 (Library.Ring.Client.Window.tail f)) :
  Logic.VerifiedMain p (fun x => x = 20) fun x => False

Theseus.Library.Ring.Client.entryWindowBody :
  Library.Ring.Client.Entry Library.Ring.window Library.Ring.Client.windowFile 3
    (Library.Ring.Client.Window.tail Library.Ring.Client.windowFile)

Theseus.Library.Ring.Client.callerWindow {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {file : String}
  (entry : Library.Ring.Client.Entry p file 3 (Library.Ring.Client.Window.tail file))
  (library : Library.Ring.Client.Provided p V A I L) : Logic.VerifiedMain p (fun x => x = 20) fun x => False

Theseus.Library.Ring.implementation {p : Program} (link : Header.Linked Library.Ring.library p) :
  Library.Ring.Client.Provided p Library.Ring.concrete Library.Ring.attached Library.Ring.iterator
    Library.Ring.IteratorResult.lifetime

Theseus.Library.Ring.verifiedWindow : Logic.VerifiedMain Library.Ring.window (fun x => x = 20) fun x => False

Theseus.Library.Ring.safeWindow : Logic.NormalResult Library.Ring.window 20

Theseus.Library.Ring.onlyWindow {o : Outcome} (path : OutcomeOf Library.Ring.window o) : o = Outcome.normal 20
```

## Integer handlers and mutable automatic variables

```lean
Theseus.Library.Catch.enter {p : Program} {m out : Memory} {j : Nat} {x : Int} {id : String} {k rest : Code}
  {stack vs : Stack} {ss : List Stmt} (scope : out.scopes = m.enter.scopes)
  (present : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x))) (nz : j ≠ 0)
  (space : out.blocks.size < 2 ^ 31)
  (whereTo :
    nextUnwind (Library.Catch.object j) rest =
      UnwindTarget.cleanup [Instr.leave] (Instr.handler (Library.Catch.arm id ss) vs :: k)) :
  Logic.To p (State.live (Instr.propagate (Library.Catch.object j) :: rest) stack out)
    (State.live (List.map Instr.exec ss ++ Library.Catch.finish j k) vs (Library.Catch.active m out id x))

Theseus.Library.Catch.kept {m out : Memory} {j : Nat} {x : Int} {id : String} (lt : j < out.blocks.size) :
  (Library.Catch.active m out id x).blocks[j]? = out.blocks[j]?

Theseus.Library.Catch.size {m out : Memory} {x : Int} {id : String} :
  (Library.Catch.active m out id x).blocks.size = out.blocks.size + 1

Theseus.Library.Catch.lookup {m out : Memory} {x : Int} {id key : String} (ne : key ≠ id) :
  (Library.Catch.active m out id x).lookup key = m.lookup key

Theseus.Library.Catch.runtime {m out : Memory} {x : Int} {id : String} (rt : m.constantFloor = none) :
  (Library.Catch.active m out id x).constantFloor = none

Theseus.Library.Catch.parameter {m out : Memory} {x : Int} {id : String} (nz : out.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  (Library.Catch.active m out id x).lookup id = Except.ok (Value.loc { block := out.blocks.size }) ∧
    Logic.Indexed.Slot (Library.Catch.active m out id x) { block := out.blocks.size } (Library.Catch.param x) 0 Ty.int
      Phase.live (Value.num x)

Theseus.Library.Catch.ticket {m out : Memory} {x : Int} {id : String} {γ : Iris.GName} (nz : out.blocks.size ≠ 0)
  (rt : m.constantFloor = none) :
  Logic.Indexed.heap γ out ⊢
    |==> (Logic.Indexed.heap γ (Library.Catch.active m out id x) ∗ Library.Catch.localRights γ out.blocks.size x)

Theseus.Library.Catch.done_other {m out final : Memory} {j : Nat} (ne : j ≠ out.blocks.size) :
  (Library.Catch.done m out final).blocks[j]? = final.blocks[j]?

Theseus.Library.Catch.done_at {m out final : Memory} {n : Nat} {x : Int} {id : String}
  (step : Logic.Indexed.Changes (Library.Catch.active m out id x) final n fun x => False) :
  (Library.Catch.done m out final).blocks[out.blocks.size]? = some none

Theseus.Library.Catch.done_error {m out final : Memory} {j n : Nat} {x : Int} {id : String}
  (present : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (step : Logic.Indexed.Changes (Library.Catch.active m out id x) final n fun x => False) :
  (Library.Catch.done m out final).blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x))

Theseus.Library.Catch.consume {m out final : Memory} {j n : Nat} {x : Int} {id : String} {γ : Iris.GName} (nz : j ≠ 0)
  (rt : m.constantFloor = none) (present : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (step : Logic.Indexed.Changes (Library.Catch.active m out id x) final n fun x => False) :
  Logic.Indexed.heap γ final ∗ Library.Catch.localRights γ out.blocks.size x ∗ Library.Catch.rights γ j x ⊢
    |==> Logic.Indexed.heap γ (Library.Catch.cleaned m out final j)

Theseus.Library.Catch.exit {p : Program} {m out final : Memory} {j n : Nat} {x : Int} {id : String} {k : Code}
  {vs : Stack} (present : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (step : Logic.Indexed.Changes (Library.Catch.active m out id x) final n fun x => False)
  (free : held (Library.Catch.object j) k = false) :
  Logic.To p (State.live (Library.Catch.finish j k) vs final) (State.live k vs (Library.Catch.cleaned m out final j))

Theseus.Library.Catch.balance {m out final : Memory} {j n d : Nat} {x : Int} {id : String} {W : Nat → Prop}
  (extend : Library.Added m.enter out d W (Eq j)) (fresh : m.blocks.size ≤ j)
  (present : out.blocks[j]? = some (some (Library.Dynamic.Rollback.errorBlock x)))
  (step : Logic.Indexed.Changes (Library.Catch.active m out id x) final n fun x => False) :
  Library.Added m (Library.Catch.cleaned m out final j) (d + 1 + n) W fun x => False

Theseus.Logic.Indexed.Automatic.Site.initInt {s : Logic.Indexed.Automatic.Site} {e : Expr} {p : Program} {z : Int}
  (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2 ^ 31)
  (value : Logic.Eval p e (s.install s.reservedInt) (Value.num z) (s.install s.reservedInt))
  (plain : ∀ (i : Info) (a : Expr), e ≠ Expr.cleanup i a) :
  Logic.Exec p (Stmt.seq [Stmt.decl { id := s.id, ty := Ty.int } e]) s.before (s.install (s.liveInt z))

Theseus.Logic.Indexed.Automatic.Site.name (s : Logic.Indexed.Automatic.Site) (b : Block) :
  (s.install b).lookup s.id = Except.ok (Value.loc s.addr)

Theseus.Logic.Indexed.Automatic.Site.intSlot {s : Logic.Indexed.Automatic.Site} {z : Int} (nz : s.blocks.size ≠ 0)
  (runtime : s.before.constantFloor = none) :
  Logic.Indexed.Slot (s.install (s.liveInt z)) s.addr (s.liveInt z) 0 Ty.int Phase.live (Value.num z)

Theseus.Logic.Indexed.Automatic.Site.readInt {s : Logic.Indexed.Automatic.Site} {p : Program} {z : Int} {i j : Info}
  (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
  Logic.Eval p (Expr.cast i "LValueToRValue" (Expr.var j s.id)) (s.install (s.liveInt z)) (Value.num z)
    (s.install (s.liveInt z))

Theseus.Logic.Indexed.Automatic.Site.writeInt {s : Logic.Indexed.Automatic.Site} {e : Expr} {p : Program} {z y : Int}
  {i j : Info} (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none)
  (rhs : Logic.Eval p e (s.install (s.liveInt z)).enter (Value.num y) (s.install (s.liveInt z)).enter) :
  Logic.Exec p (Stmt.block [Stmt.eval (Expr.binary i "=" (Expr.var j s.id) e)]) (s.install (s.liveInt z))
    (s.install (s.liveInt y))

Theseus.Library.Mini.Append.target {s : Library.Mini.Site} {q : Library.Mini.State} {j : Nat} (space : q.size < q.cap)
  (hit : Library.Mini.Append.targets s q j) : q.owns s j

Theseus.Library.Mini.Append.stored {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {b : Library.Mini.Budget} {t : Block} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (item : Library.Mini.ItemAt m q.plan x) (fresh : ∀ (j : Nat), x.owns j → ¬q.touches s j) (space : q.size < q.cap)
  (fits : Logic.Fits x.value) (tab : Library.Mini.LiveTable m q.table t q.items q.cap) :
  have mid := Library.Mini.Append.bind m q t x;
  have out := Library.Mini.Append.increase mid s q x;
  Library.Mini.VectorAt mid s q ∧
    (q.push x).Legal ∧
      Logic.Indexed.Changes m out 0 (Library.Mini.Append.targets s q) ∧
        Library.Mini.Ready out s (q.push x) ∧ Library.Mini.PlanAt out q.plan b

Theseus.Library.Mini.Append.spare {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  (h : Library.Mini.Ready m s q) (space : q.size < q.cap) : ∃ t, Library.Mini.LiveTable m q.table t q.items q.cap
```

## Vector caller frames and observations

```lean
Theseus.Library.Mini.Caller.Observation.combine {p : Program} {x y z : Value} {i : Info} {op : String} {m : Memory}
  {k : Code} {vs : Stack} {rev : Bool} (same : ∀ (a b : Addr), x = Value.ptr a → y = Value.ptr b → a = b)
  (compute : binaryOp m i.ty op (operands rev x y).fst (operands rev x y).snd = Except.ok (m, z)) :
  Logic.To p (State.live (Instr.binary i op rev :: k) (x :: y :: vs) m) (State.live k (z :: vs) m)

Theseus.Library.Mini.Caller.Observation.binary {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {l r : Expr} {x y z : Value}
  {n d : Nat} {i : Info} {op : String} (left : Library.Mini.Caller.Observation p c s q b base l x n)
  (right : Library.Mini.Caller.Observation p c s q b base r y d)
  (ordinary : binaryCode i op l r = [Instr.eval l, Instr.eval r, Instr.binary i op false])
  (flat : callTree? (Expr.binary i op l r) = none) (scalar : Scalar.region? p i op l r = none)
  (same : ∀ (a b : Addr), x = Value.ptr a → y = Value.ptr b → a = b)
  (compute : ∀ (m : Memory), binaryOp m i.ty op x y = Except.ok (m, z)) :
  Library.Mini.Caller.Observation p c s q b base (Expr.binary i op l r) z (n + d)

Theseus.Library.Mini.Caller.Observation.either {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {l r : Expr} {n d : Nat}
  {pos : String} (left : Library.Mini.Caller.Observation p c s q b base l (Value.num 0) n)
  (right : Library.Mini.Caller.Observation p c s q b base r (Value.num 0) d) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.either pos l r) (Value.num 0) (n + d)

Theseus.Library.Mini.Caller.Observation.number {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {pos : String} {n : Int}
  (fit : Logic.Fits n) : Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.lit pos n) (Value.num n) 0

Theseus.Library.Mini.Caller.Observation.fromLocal {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {x : Value} {pos id : String}
  {ty : Ty} {a : Addr} {blk : Block} {g : Nat} (name : base.lookup id = Except.ok (Value.loc a))
  (slot : Logic.Indexed.Slot base a blk g ty Phase.live x) (readable : x ≠ Value.uninit) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.load ty id pos) x 0

Theseus.Library.Mini.Caller.Observation.eqInt {u : Int} (m : Memory) :
  binaryOp m Ty.bool "!=" (Value.num u) (Value.num u) = Except.ok (m, Value.num 0)

Theseus.Library.Mini.Caller.Observation.eqPtr {a : Addr} (m : Memory) :
  binaryOp m Ty.bool "!=" (Value.ptr a) (Value.ptr a) = Except.ok (m, Value.num 0)

Theseus.Library.Mini.Caller.Observation.plus {u v : Int} (fit : Logic.Fits (u + v)) (m : Memory) :
  binaryOp m Ty.int "+" (Value.num u) (Value.num v) = Except.ok (m, Value.num (u + v))

Theseus.Library.Mini.Caller.Observation.mul {u v : Int} (fit : Logic.Fits (u * v)) (m : Memory) :
  binaryOp m Ty.int "*" (Value.num u) (Value.num v) = Except.ok (m, Value.num (u * v))

Theseus.Library.Mini.Caller.Frame.advance {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q u : Library.Mini.State} {m out : Memory}
  {cost : Nat} (h : Library.Mini.Caller.Frame c g d z q m) (shared : u.plan = q.plan)
  (step : Library.Added m out cost (q.touches d.site) u.dynamic)
  (fresh : ∀ (j : Nat), u.dynamic j → ¬q.dynamic j → m.blocks.size ≤ j)
  (expire : ∀ (j : Nat), q.dynamic j → ¬u.dynamic j → out.blocks[j]? = some none) (valid : c.v.live d.site u out)
  (plan : c.pv.live u.plan out) : Library.Mini.Caller.Frame c g d z u out

Theseus.Library.Mini.Caller.Frame.grown {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q u : Library.Mini.State} {m out : Memory}
  {cost : Nat} (h : Library.Mini.Caller.Frame c g d z q m) (step : Library.Mini.Grow.Completed m out d.site q u cost)
  (valid : c.v.live d.site u out) (plan : c.pv.live u.plan out) : Library.Mini.Caller.Frame c g d z u out

Theseus.Library.Mini.Caller.Frame.change {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m out : Memory}
  {cost : Nat} (h : Library.Mini.Caller.Frame c g d z q m) (step : Logic.Indexed.Changes m out cost q.plan.owns)
  (valid : c.v.live d.site q out) (plan : c.pv.live q.plan out) : Library.Mini.Caller.Frame c g d z q out

Theseus.Library.Mini.Caller.Frame.observed {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m out : Memory}
  {cost : Nat} (h : Library.Mini.Caller.Frame c g d z q m) (step : Logic.Indexed.Changes m out cost fun x => False)
  (valid : c.v.live d.site q out) : Library.Mini.Caller.Frame c g d z q out

Theseus.Library.Mini.Caller.Frame.charged {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m out : Memory}
  {cost : Nat} {p : Program} (h : Library.Mini.Caller.Frame c g d z q m) (spec : Library.Mini.Caller.Spec p c)
  (step : Logic.Indexed.Changes m out cost q.plan.owns) (plan : c.pv.live q.plan out) :
  Library.Mini.Caller.Frame c g d z q out

Theseus.Library.Mini.Caller.Frame.first_safe {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  (h : Library.Mini.Caller.Frame c g d z q m) (j : Nat) (own : d.first.owns j) : ¬q.touches d.site j

Theseus.Library.Mini.Caller.Frame.second_safe {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  (h : Library.Mini.Caller.Frame c g d z q m) (j : Nat) (own : d.second.owns j) : ¬q.touches d.site j

Theseus.Library.Mini.Caller.Frame.pointer_safe {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  (h : Library.Mini.Caller.Frame c g d z q m) {x : Library.Mini.Caller.Saved} (there : x ∈ z) :
  ¬q.touches d.site x.index

Theseus.Library.Mini.Caller.literal {m : Memory} {p : Program} {s : String} {n : Int} (fits : Logic.Fits n) :
  Logic.Eval p (Library.Mini.Caller.lit s n) m (Value.num n) m

Theseus.Library.Mini.Caller.negative {m : Memory} {p : Program} {s pos : String} :
  Logic.Eval p (Library.Mini.Caller.disable s pos) m (Value.num (-1)) m

Theseus.Library.Mini.Caller.Frame.names {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {a : Library.Mini.Caller.Input} (h : Library.Mini.Caller.Frame c g d z q m) (ok : Library.Mini.Caller.Valid g a) :
  m.lookup g.vector = Except.ok (Value.loc d.site.loc) ∧
    m.lookup g.plan = Except.ok (Value.loc q.plan.loc) ∧
      m.lookup g.lhs = Except.ok (Value.loc d.first.loc) ∧ m.lookup g.rhs = Except.ok (Value.loc d.second.loc)

Theseus.Library.Mini.Caller.Frame.receiver {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {a : Library.Mini.Caller.Input} {s : String} (h : Library.Mini.Caller.Frame c g d z q m)
  (ok : Library.Mini.Caller.Valid g a) :
  Logic.Eval p (Library.Mini.Caller.mutable g.vector s) m (Value.ptr d.site.loc) m

Theseus.Library.Mini.Caller.Frame.reference {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {a : Library.Mini.Caller.Input} {s : String} (h : Library.Mini.Caller.Frame c g d z q m)
  (ok : Library.Mini.Caller.Valid g a) :
  Logic.Eval p (Library.Mini.Caller.variableAt Library.Mini.planTy g.plan s) m (Value.loc q.plan.loc) m

Theseus.Library.Mini.Caller.Frame.left {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {a : Library.Mini.Caller.Input} {s : String} (h : Library.Mini.Caller.Frame c g d z q m)
  (ok : Library.Mini.Caller.Valid g a) : Logic.Eval p (Library.Mini.Caller.external g.lhs s) m (Value.loc d.first.loc) m

Theseus.Library.Mini.Caller.Frame.right {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {a : Library.Mini.Caller.Input} {s : String} (h : Library.Mini.Caller.Frame c g d z q m)
  (ok : Library.Mini.Caller.Valid g a) :
  Logic.Eval p (Library.Mini.Caller.external g.rhs s) m (Value.loc d.second.loc) m

Theseus.Library.Mini.Caller.Observation.pure {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {e : Expr} {x : Value}
  (eval : ∀ {m : Memory} {cost : Nat}, Library.Mini.Caller.Quiet base m cost → Logic.Eval p e m x m) :
  Library.Mini.Caller.Observation p c s q b base e x 0

Theseus.Library.Mini.Caller.Observation.read {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {e : Expr} {x : Value} {n : Nat}
  (h :
    ∀ {γ : Iris.GName} {m : Memory} {i : Nat} {k : Code} {vs : Stack},
      Library.Mini.Caller.Quiet base m i →
        c.v.live s q m →
          Logic.Object.Ordinary k → m.blocks.size + n ≤ 2 ^ 31 → Library.Mini.Read γ p c.v s q m e x n k vs) :
  Library.Mini.Caller.Observation p c s q b base e x n

Theseus.Library.Mini.Caller.Observation.counter {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos : String}
  (spec : Library.Mini.Caller.Spec p c) (name : base.lookup id = Except.ok (Value.loc q.plan.loc)) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.count id pos) (Value.num b.destroyed) 0

Theseus.Library.Mini.Caller.Observation.constant_self {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {base : Memory} {p : Program} {id pos : String} {m : Memory} {cost : Nat}
  (after : Library.Mini.Caller.Quiet base m cost) (live : c.v.live s q m)
  (name : base.lookup id = Except.ok (Value.loc s.loc)) :
  Logic.Eval p (Library.Mini.Caller.constant id pos) m (Value.ptr s.loc) m

Theseus.Library.Mini.Caller.Observation.atIndex {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos idx : String} {j : Nat}
  {item : Library.Mini.Item} (spec : Library.Mini.Caller.Spec p c) (name : base.lookup id = Except.ok (Value.loc s.loc))
  (view : q.Borrow j item) (fits : Logic.Fits ↑j) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.atIndex id pos idx j) (Value.loc item.loc) 2

Theseus.Library.Mini.Caller.Observation.field {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos idx : String} {j : Nat}
  {item : Library.Mini.Item} (spec : Library.Mini.Caller.Spec p c) (name : base.lookup id = Except.ok (Value.loc s.loc))
  (view : q.Borrow j item) (fits : Logic.Fits ↑j) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.readValue id pos idx j) (Value.num item.value) 2

Theseus.Library.Mini.Caller.Observation.address {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos idx : String}
  {item : Library.Mini.Item} {addr : String} (spec : Library.Mini.Caller.Spec p c)
  (name : base.lookup id = Except.ok (Value.loc s.loc)) (view : q.Borrow 0 item) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.readAddress id addr pos idx) (Value.ptr item.loc)
    2

Theseus.Library.Mini.Caller.Observation.size {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos : String}
  (spec : Library.Mini.Caller.Spec p c) (name : base.lookup id = Except.ok (Value.loc s.loc)) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.getter id Library.Mini.sizeName pos)
    (Value.num ↑q.size) 1

Theseus.Library.Mini.Caller.Observation.capacity {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {base : Memory} {p : Program} {id pos : String}
  (spec : Library.Mini.Caller.Spec p c) (name : base.lookup id = Except.ok (Value.loc s.loc)) :
  Library.Mini.Caller.Observation p c s q b base (Library.Mini.Caller.getter id Library.Mini.capacityName pos)
    (Value.num ↑q.cap) 1

Theseus.Library.Mini.Caller.readAt {q : Library.Mini.State} {j : Nat} {n : Int} (hit : q.contents[j]? = some n) :
  ∃ x, q.Borrow j x ∧ x.value = n

Theseus.Library.Mini.Caller.Pair.first {a : Library.Mini.Caller.Input} {q : Library.Mini.State}
  (h : Library.Mini.Caller.Pair a q) : ∃ x, q.Borrow 0 x ∧ x.value = a.x

Theseus.Library.Mini.Caller.Pair.last {a : Library.Mini.Caller.Input} {q : Library.Mini.State}
  (h : Library.Mini.Caller.Pair a q) : ∃ x, q.Borrow a.index x ∧ x.value = a.last

Theseus.Library.Mini.Caller.counted_one {q : Library.Mini.State} (size : q.size = 1) :
  Library.Mini.counted (Library.Mini.Caller.unlimited 0) q.items = Library.Mini.Caller.unlimited 1

Theseus.Library.Mini.Caller.fill {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {m : Memory} {p : Program} {a : Library.Mini.Caller.Input} {γ : Iris.GName}
  {k : Code} {w : Logic.Word} {Φ : Logic.Post} {r : Library.Mini.Plan} (spec : Library.Mini.Caller.Spec p c)
  (ok : Library.Mini.Caller.Valid g a) (h : Library.Mini.Caller.Frame c g d none (Library.Mini.State.empty r) m)
  (first : d.first.value = a.x) (second : d.second.value = a.y) (ord : Logic.Object.Ordinary k)
  (safe : Library.Mini.Caller.Safe k) (room : m.blocks.size ≤ 22)
  (next :
    ∀ (u : Library.Mini.State) (out : Memory) (word : Logic.Word),
      Library.Mini.Caller.Frame c g d none u out →
        Library.Mini.Caller.Pair a u →
          out.blocks.size ≤ 83 →
            Logic.Indexed.heap γ out ∗ c.loan γ d u (Library.Mini.Caller.unlimited 1) ∗ d.sources c γ u.plan ⊢
              Logic.wp p (State.live k [] out) word Φ) :
  Logic.Indexed.heap γ m ∗ c.loan γ d (Library.Mini.State.empty r) Library.Mini.Budget.initial ∗ d.sources c γ r ⊢
    Logic.wp p (State.live (List.map Instr.exec (Library.Mini.Caller.pushes g) ++ k) [] m) w Φ

Theseus.Library.Mini.Caller.Placement.step1 {g : Library.Mini.Caller.File} {m : Memory}
  (h :
    Library.Mini.LocalEffect (Library.Mini.Caller.Placement.initialSite g) m
      (Library.Mini.Caller.Placement.initialSite g).planScope) :
  (Library.Mini.Caller.Placement.vector g m).before = m

Theseus.Library.Mini.Caller.Placement.step2 {g : Library.Mini.Caller.File} {m u : Memory}
  (h : Library.Mini.Created (Library.Mini.Caller.Placement.vector g m) u) :
  (Library.Mini.Caller.Placement.first g m u).before = u

Theseus.Library.Mini.Caller.Placement.step3 {g : Library.Mini.Caller.File} {m u v : Memory}
  (h :
    Library.Mini.LocalEffect (Library.Mini.Caller.Placement.first g m u) v
      (Library.Mini.Caller.Placement.first g m u).trackedScope) :
  (Library.Mini.Caller.Placement.second g m u v).before = v

Theseus.Library.Mini.Caller.Placement.scope {g : Library.Mini.Caller.File} {a : Library.Mini.Caller.Input}
  {m u v : Memory} (h1 : (Library.Mini.Caller.Placement.initialSite g).bs.size < m.blocks.size)
  (h2 : m.blocks.size < u.blocks.size) (h3 : u.blocks.size < v.blocks.size) :
  (Library.Mini.Caller.Placement.second g m u v).trackedScope =
    (Library.Mini.Caller.Placement.owners g a m u v).scope g (Library.Mini.Caller.Placement.plan g)

Theseus.Library.Mini.Caller.Placement.frame {g : Library.Mini.Caller.File} {a : Library.Mini.Caller.Input}
  {m u v out : Memory} {c : Library.Mini.Caller.Views}
  (h1 :
    Library.Mini.LocalEffect (Library.Mini.Caller.Placement.initialSite g) m
      (Library.Mini.Caller.Placement.initialSite g).planScope)
  (h2 : Library.Mini.Created (Library.Mini.Caller.Placement.vector g m) u)
  (h3 :
    Library.Mini.LocalEffect (Library.Mini.Caller.Placement.first g m u) v
      (Library.Mini.Caller.Placement.first g m u).trackedScope)
  (h4 :
    Library.Mini.LocalEffect (Library.Mini.Caller.Placement.second g m u v) out
      (Library.Mini.Caller.Placement.second g m u v).trackedScope)
  (live :
    c.v.live (Library.Mini.Caller.Placement.vector g m).site
      (Library.Mini.State.empty (Library.Mini.Caller.Placement.plan g)) u)
  (valid : c.pv.live (Library.Mini.Caller.Placement.plan g) out)
  (left :
    c.lv.live v (Library.Mini.Caller.Placement.plan g) ((Library.Mini.Caller.Placement.first g m u).item a.x) g.lhs)
  (right :
    c.lv.live out (Library.Mini.Caller.Placement.plan g) ((Library.Mini.Caller.Placement.second g m u v).item a.y)
      g.rhs) :
  Library.Mini.Caller.Frame c g (Library.Mini.Caller.Placement.owners g a m u v) none
      (Library.Mini.State.empty (Library.Mini.Caller.Placement.plan g)) out ∧
    out.blocks.size ≤ 22

Theseus.Library.Mini.Caller.paid {d : Int} {b : Library.Mini.Budget} {n : Nat}
  (h : Library.Mini.Copy.Passed (Library.Mini.Caller.unlimited d) n b) : b = Library.Mini.Caller.unlimited d

Theseus.Library.Mini.Caller.pushRule {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {γ : Iris.GName} {k : Code} {src : Library.Mini.Item} {n : Int} (spec : Library.Mini.Caller.Spec p c)
  (h : Library.Mini.Caller.Frame c g d z q m) (input : Library.Mini.Append.Input c.lv.borrow m d.site q src)
  (legal : (Library.Mini.Caller.unlimited n).Legal) (full : q.size = q.cap) (space : q.size < Library.Mini.limit)
  (ord : Logic.Object.Ordinary k) (safe : Library.Mini.Caller.Safe k)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) :
  Logic.Indexed.Invocation γ p Library.Mini.pushName [Value.ptr d.site.loc, Value.loc src.loc] m
    (c.loan γ d q (Library.Mini.Caller.unlimited n)) (Instr.drop :: k) [] (Library.Mini.Caller.pushed c γ m d q src n)

Theseus.Library.Mini.Caller.pushResult {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {γ : Iris.GName} {k : Code} {w : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  {src : Library.Mini.Item} {n : Int} (h : Library.Mini.Caller.Frame c g d z q m)
  (next : Library.Mini.Caller.PushCont p c γ g m d z q src n k R w Φ) (e : Logic.Exit) (out : Memory)
  (word : Logic.Word) :
  Logic.Indexed.heap γ out ∗ Library.Mini.Caller.pushed c γ m d q src n e out word ∗ R ⊢
    Logic.wp p (Logic.resume (Instr.drop :: k) [] e out) (w ++ word) Φ

Theseus.Library.Mini.Caller.pushLocal {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {z : Option Library.Mini.Caller.Saved} {q : Library.Mini.State} {m : Memory}
  {p : Program} {γ : Iris.GName} {k : Code} {w : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  {src : Library.Mini.Item} {n : Int} {a : Library.Mini.Caller.Input} {pos : String} {arg : Expr}
  (spec : Library.Mini.Caller.Spec p c) (ok : Library.Mini.Caller.Valid g a) (h : Library.Mini.Caller.Frame c g d z q m)
  (input : Library.Mini.Append.Input c.lv.borrow m d.site q src) (source : Logic.Eval p arg m (Value.loc src.loc) m)
  (legal : (Library.Mini.Caller.unlimited n).Legal) (full : q.size = q.cap) (space : q.size < Library.Mini.limit)
  (ord : Logic.Object.Ordinary k) (safe : Library.Mini.Caller.Safe k) (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31)
  (next : Library.Mini.Caller.PushCont p c γ g m d z q src n k R w Φ) :
  Logic.Indexed.heap γ m ∗ c.loan γ d q (Library.Mini.Caller.unlimited n) ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Mini.Caller.modify g.vector Library.Mini.pushName pos arg) :: k) [] m) w
      Φ

Theseus.Library.Mini.Caller.Saved.beginSave {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {q : Library.Mini.State} {m : Memory} {x : Library.Mini.Item} {p : Program}
  {k : Code} (h : Library.Mini.Caller.Frame c g d none q m) (room : m.blocks.size < 2 ^ 31) :
  Logic.To p (State.live (Instr.exec (Library.Mini.Caller.save g) :: k) [] m)
    (State.live (Instr.eval (Library.Mini.Caller.Saved.target g) :: Library.Mini.Caller.Saved.init g m :: k) []
      (Library.Mini.Caller.Saved.destination g d q.plan m x))

Theseus.Library.Mini.Caller.Saved.frame {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {q : Library.Mini.State} {m u out : Memory} {x : Library.Mini.Item} {p : Program}
  (spec : Library.Mini.Caller.Spec p c) (h : Library.Mini.Caller.Frame c g d none q m)
  (after : Library.Mini.Caller.Quiet (Library.Mini.Caller.Saved.destination g d q.plan m x) u 2)
  (commit : u.initScalar { block := m.blocks.size } (Value.ptr x.loc) = Except.ok out)
  (present : out.blocks[m.blocks.size]? = some (some ((Library.Mini.Caller.Saved.capture m x).block g.keep))) :
  Library.Mini.Caller.Frame c g d (some (Library.Mini.Caller.Saved.capture m x)) q out ∧
    out.blocks.size = m.blocks.size + 3

Theseus.Library.Mini.Caller.Saved.captureFirst {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {q : Library.Mini.State} {m : Memory} {x : Library.Mini.Item} {γ : Iris.GName}
  {p : Program} {k : Code} {w : Logic.Word} {Φ : Logic.Post} {b : Library.Mini.Budget} {R : Logic.Assertion}
  {a : Library.Mini.Caller.Input} (spec : Library.Mini.Caller.Spec p c) (ok : Library.Mini.Caller.Valid g a)
  (h : Library.Mini.Caller.Frame c g d none q m) (view : q.Borrow 0 x) (ord : Logic.Object.Ordinary k)
  (room : m.blocks.size + 3 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Mini.Caller.Frame c g d (some (Library.Mini.Caller.Saved.capture m x)) q out →
        out.blocks.size = m.blocks.size + 3 →
          Logic.Indexed.heap γ out ∗ c.loan γ d q b ∗ R ∗ (Library.Mini.Caller.Saved.capture m x).rights γ ⊢
            Logic.wp p (State.live k [] out) w Φ) :
  Logic.Indexed.heap γ m ∗ c.loan γ d q b ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Mini.Caller.save g) :: k) [] m) w Φ

Theseus.Library.Mini.Caller.setCounter {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {q : Library.Mini.State} {m : Memory} {γ : Iris.GName} {p : Program} {k : Code}
  {w : Logic.Word} {Φ : Logic.Post} {b : Library.Mini.Budget} {R : Logic.Assertion} {a : Library.Mini.Caller.Input}
  {pos : String} {n : Int} {arg : Expr} {z : Option Library.Mini.Caller.Saved} {ch : Library.Mini.Charge}
  (spec : Library.Mini.Caller.Spec p c) (ok : Library.Mini.Caller.Valid g a) (h : Library.Mini.Caller.Frame c g d z q m)
  (rhs : Logic.Eval p arg m (Value.num n) m) (fits : Logic.Fits n)
  (next :
    ∀ (out : Memory),
      Library.Mini.Caller.Frame c g d z q out →
        out.blocks.size = m.blocks.size →
          Logic.Indexed.heap γ out ∗ c.loan γ d q (b.replace ch n) ∗ R ⊢ Logic.wp p (State.live k [] out) w Φ) :
  Logic.Indexed.heap γ m ∗ c.loan γ d q b ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Mini.Caller.assign g.plan pos ch arg) :: k) [] m) w Φ

Theseus.Library.Mini.Caller.Saved.held_keys {k : Logic.Key} {j : Nat}
  (mem : k ∈ List.map Prod.fst (Library.Mini.Caller.Saved.held j)) : k.fst = j

Theseus.Library.Mini.Caller.Saved.runtime (g : Library.Mini.Caller.File) (d : Library.Mini.Caller.Owners)
  (r : Library.Mini.Plan) (m : Memory) (x : Library.Mini.Item) :
  (Library.Mini.Caller.Saved.destination g d r m x).constantFloor = none

Theseus.Library.Mini.Caller.Saved.early {g : Library.Mini.Caller.File} {d : Library.Mini.Caller.Owners} {m : Memory}
  {x : Library.Mini.Item} {j : Nat} {r : Library.Mini.Plan} (lt : j < m.blocks.size) :
  (Library.Mini.Caller.Saved.destination g d r m x).blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Caller.Saved.place {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {d : Library.Mini.Caller.Owners} {q : Library.Mini.State} {m : Memory} {γ : Iris.GName}
  (h : Library.Mini.Caller.Frame c g d none q m) (x : Library.Mini.Item) :
  Logic.Indexed.heap γ m ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Mini.Caller.Saved.destination g d q.plan m x) ∗
        Logic.tickets γ (Library.Mini.Caller.Saved.held m.blocks.size))

Theseus.Library.Mini.Caller.Saved.slot {u : Memory} {ptr : Library.Mini.Caller.Saved} {id : String} (nz : ptr.index ≠ 0)
  (here : u.blocks[ptr.index]? = some (some (ptr.block id))) (rt : u.constantFloor = none) :
  Logic.Indexed.Slot u ptr.loc (ptr.block id) 0 Library.Mini.ptrTy Phase.live (Value.ptr ptr.pointer)

Theseus.Library.Mini.Caller.Saved.beginLife {m u : Memory} {γ : Iris.GName} {ptr : Library.Mini.Caller.Saved}
  {id : String} (nz : ptr.index ≠ 0) (old : m.blocks[ptr.index]? = some (some (Library.Mini.Caller.pending id)))
  (here : u.blocks[ptr.index]? = some (some (ptr.block id)))
  (keep : ∀ (j : Nat), j ≠ ptr.index → u.blocks[j]? = m.blocks[j]?) (rt : u.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Logic.tickets γ (Library.Mini.Caller.Saved.held ptr.index) ⊢
    |==> (Logic.Indexed.heap γ u ∗ ptr.rights γ)

Theseus.Library.Mini.clientEntry : Library.Mini.Caller.Entry Library.Mini.program Library.Mini.file Library.Mini.input

Theseus.Library.Mini.clientValid : Library.Mini.Caller.Valid Library.Mini.file Library.Mini.input

Theseus.Library.Mini.clientAnswer : Library.Mini.input.answer = 42

Theseus.Library.Mini.Caller.Valid.planIds {g : Library.Mini.Caller.File} {a : Library.Mini.Caller.Input}
  (ok : Library.Mini.Caller.Valid g a) : g.plan ≠ g.vector ∧ g.plan ≠ g.lhs ∧ g.plan ≠ g.rhs

Theseus.Library.Mini.Caller.declarePlan {c : Library.Mini.Caller.Views} {p : Program} {γ : Iris.GName} {k : Code}
  {Φ : Logic.Post} {f : Library.Mini.Fresh} {i : Info} (spec : Library.Mini.PlanDeclaration p c.pv)
  (type : i.ty = Library.Mini.planTy) (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none)
  (room : f.bs.size + 5 ≤ 2 ^ 31)
  (next :
    ∀ (m : Memory),
      Library.Mini.LocalEffect f m f.planScope →
        c.pv.live f.plan m →
          Logic.Indexed.heap γ m ∗ c.pv.own γ f.plan Library.Mini.Budget.initial ⊢
            Logic.wp p (State.live k [] m) [] Φ) :
  Logic.Indexed.heap γ f.before ⊢
    Logic.wp p (State.live (Instr.exec (Library.Mini.LocalPlan.stmt f i) :: k) [] f.before) [] Φ

Theseus.Library.Mini.Caller.declareLocal {c : Library.Mini.Caller.Views} {p : Program} {γ : Iris.GName} {k : Code}
  {Φ : Logic.Post} {f : Library.Mini.Fresh} {i j l : Info} {r : Library.Mini.Plan} {n : Int} {R : Logic.Assertion}
  (spec : Library.Mini.LocalDeclaration p c.lv c.pv) (type : i.ty = Library.Mini.trackedTy) (int : j.ty = Ty.int)
  (fits : Logic.Fits n) (live : c.pv.live r f.before) (name : f.before.lookup r.id = Except.ok (Value.loc r.loc))
  (ne : r.id ≠ f.id) (room : f.bs.size + 5 ≤ 2 ^ 31)
  (next :
    ∀ (m : Memory),
      Library.Mini.LocalEffect f m f.trackedScope →
        c.pv.live r m →
          c.lv.live m r (f.item n) f.id →
            Logic.Indexed.heap γ m ∗ R ∗ c.pv.own γ r Library.Mini.Budget.initial ∗ c.lv.own γ r (f.item n) ⊢
              Logic.wp p (State.live k [] m) [] Φ) :
  Logic.Indexed.heap γ f.before ∗ R ∗ c.pv.own γ r Library.Mini.Budget.initial ⊢
    Logic.wp p (State.live (Instr.exec (Library.Mini.LocalTracked.stmt f i j l r n) :: k) [] f.before) [] Φ

Theseus.Library.Mini.Caller.start {c : Library.Mini.Caller.Views} {g : Library.Mini.Caller.File}
  {a : Library.Mini.Caller.Input} {p : Program} {γ : Iris.GName} {k : Code} {Φ : Logic.Post}
  (spec : Library.Mini.Caller.Spec p c) (ok : Library.Mini.Caller.Valid g a)
  (next : Library.Mini.Caller.starts p c γ g a k Φ) :
  Logic.Indexed.heap γ { }.enter ⊢
    Logic.wp p (State.live (List.map Instr.exec (Library.Mini.Caller.prologue g a) ++ k) [] { }.enter) [] Φ

Theseus.Library.Mini.Caller.Observation.check {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {m : Memory} {p : Program} {g : Library.Mini.Caller.File}
  {x : Library.Mini.Item} {id : String} {code : Int} {row : Nat} (spec : Library.Mini.Caller.Spec p c)
  (h : Library.Mini.Caller.Handler g s q x m id code) (lo : Logic.Fits code) (hi : Logic.Fits b.destroyed) :
  Library.Mini.Caller.Observation p c s q b m (Library.Mini.Caller.checkCounters g row id code b.destroyed)
    (Value.num 0) 0

Theseus.Library.Mini.Caller.Observation.saved {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {m : Memory} {p : Program} {g : Library.Mini.Caller.File}
  {x : Library.Mini.Item} {id : String} {code : Int} {row col : Nat} (spec : Library.Mini.Caller.Spec p c)
  (h : Library.Mini.Caller.Handler g s q x m id code) (view : q.Borrow 0 x) :
  Library.Mini.Caller.Observation p c s q b m (Library.Mini.Caller.addressTest g row col) (Value.num 0) 2

Theseus.Library.Mini.Caller.Observation.getterOutside {p : Program} {key fn pos num : String} :
  Scalar.region? p (Library.Mini.Caller.value Ty.bool pos) "!=" (Library.Mini.Caller.getter key fn pos)
      (Library.Mini.Caller.lit num 2) =
    none

Theseus.Library.Mini.Caller.Observation.copied {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {m : Memory} {p : Program} {g : Library.Mini.Caller.File}
  {a : Library.Mini.Caller.Input} {x : Library.Mini.Item} (spec : Library.Mini.Caller.Spec p c)
  (h : Library.Mini.Caller.Handler g s q x m g.copyCode 72) (view : q.Borrow 0 x) (pair : Library.Mini.Caller.Pair a q)
  (ok : Library.Mini.Caller.Valid g a) (cost : b.destroyed = a.afterCopy) :
  Library.Mini.Caller.Observation p c s q b m (Library.Mini.Caller.copyTest g a) (Value.num 0) 4

Theseus.Library.Mini.Caller.Observation.moved {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {m : Memory} {p : Program} {g : Library.Mini.Caller.File}
  {a : Library.Mini.Caller.Input} {x : Library.Mini.Item} (spec : Library.Mini.Caller.Spec p c)
  (h : Library.Mini.Caller.Handler g s q x m g.moveCode 71) (view : q.Borrow 0 x) (val : x.value = a.x)
  (ok : Library.Mini.Caller.Valid g a) (cost : b.destroyed = a.afterMove) :
  Library.Mini.Caller.Observation p c s q b m (Library.Mini.Caller.moveTest g a) (Value.num 0) 4

Theseus.Library.Mini.Caller.Observation.result {c : Library.Mini.Caller.Views} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {m : Memory} {p : Program} {g : Library.Mini.Caller.File}
  {a : Library.Mini.Caller.Input} {row : Nat} (spec : Library.Mini.Caller.Spec p c) (ok : Library.Mini.Caller.Valid g a)
  (name : m.lookup g.vector = Except.ok (Value.loc s.loc)) (contents : q.contents = [a.x, a.y, a.last]) :
  Library.Mini.Caller.Observation p c s q b m (Library.Mini.Caller.answer g row) (Value.num a.answer) 6
```

## Local plans, tracked objects and storage identity

```lean
Theseus.Library.Mini.PlanAt.setting {m : Memory} {r : Library.Mini.Plan} {b : Library.Mini.Budget}
  {c : Library.Mini.Charge} {n : Int} (h : Library.Mini.PlanAt m r b) :
  Library.Mini.PlanAt (c.setting m r b n) r (b.replace c n)

Theseus.Library.Mini.PlanAt.counter {p : Program} {m : Memory} {r : Library.Mini.Plan} {b : Library.Mini.Budget}
  {e : Expr} {i : Info} {c : Library.Mini.Charge} (h : Library.Mini.PlanAt m r b)
  (self : Logic.Eval p e m (Value.loc r.loc) m) : Logic.Eval p (Expr.member i e c.id) m (Value.loc (c.address r)) m

Theseus.Library.Mini.PlanAt.counter_read {p : Program} {m : Memory} {r : Library.Mini.Plan} {b : Library.Mini.Budget}
  {e : Expr} {i j : Info} (h : Library.Mini.PlanAt m r b) (self : Logic.Eval p e m (Value.loc r.loc) m) :
  Logic.Eval p (Library.Mini.destructionCount e i j) m (Value.num b.destroyed) m

Theseus.Library.Mini.counters (p : Program) : Library.Mini.Counters p Library.Mini.concretePlan

Theseus.Library.Mini.LocalEffect.cover_plan {f : Library.Mini.Fresh} {m : Memory} {j : Nat} {b : Block}
  (h : Library.Mini.LocalEffect f m f.planScope) (live : m.blocks[j]? = some (some b)) :
  f.plan.owns j ∨ f.bs[j]? = some (some b)

Theseus.Library.Mini.Created.cover {f : Library.Mini.Fresh} {m : Memory} {j : Nat} {b : Block}
  (h : Library.Mini.Created f m) (live : m.blocks[j]? = some (some b)) : f.site.owns j ∨ f.bs[j]? = some (some b)

Theseus.Library.Mini.LocalEffect.cover_local {f : Library.Mini.Fresh} {m : Memory} {n : Int} {j : Nat} {b : Block}
  (h : Library.Mini.LocalEffect f m f.trackedScope) (live : m.blocks[j]? = some (some b)) :
  (f.item n).owns j ∨ f.bs[j]? = some (some b)

Theseus.Library.Mini.localBatch.keys {r : Library.Mini.Plan} {x : Library.Mini.Item} :
  List.map Prod.fst (Library.Mini.localBatch r x) = List.map Prod.fst (Library.Mini.itemBatch r x)

Theseus.Library.Mini.localBatch.valid {m : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {id : String}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Mini.LocalItem m r x id) (mem : (k, e) ∈ Library.Mini.localBatch r x) :
  Logic.Indexed.Valid m k e

Theseus.Library.Mini.localBatch.covers {m : Memory} {r : Library.Mini.Plan} {x : Library.Mini.Item} {id : String}
  (h : Library.Mini.LocalItem m r x id) : Logic.Indexed.Covers m (Library.Mini.localBatch r x) x.owns

Theseus.Library.Mini.LocalEffect.issuePlan {γ : Iris.GName} {out : Memory} {f : Library.Mini.Fresh}
  (h : Library.Mini.LocalEffect f out f.planScope) (plan : Library.Mini.PlanAt out f.plan Library.Mini.Budget.initial) :
  Logic.Indexed.heap γ f.before ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.budget γ f.plan Library.Mini.Budget.initial)

Theseus.Library.Mini.LocalEffect.issueItem {γ : Iris.GName} {out : Memory} {f : Library.Mini.Fresh}
  {r : Library.Mini.Plan} {n : Int} (h : Library.Mini.LocalEffect f out f.trackedScope)
  (live : Library.Mini.LocalItem out r (f.item n) f.id) :
  Logic.Indexed.heap γ f.before ⊢ |==> (Logic.Indexed.heap γ out ∗ Library.Mini.localView.own γ r (f.item n))

Theseus.Library.Mini.LocalItem.retire {γ : Iris.GName} {m out : Memory} {r : Library.Mini.Plan}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} {id : String} (h : Library.Mini.LocalItem m r x id)
  (before : Library.Mini.PlanAt m r b) (after : Library.Mini.PlanAt out r b.record)
  (same : ∀ (j : Nat), j < m.blocks.size → ¬x.owns j → ¬r.owns j → out.blocks[j]? = m.blocks[j]?) :
  Logic.Indexed.heap γ m ∗ Library.Mini.budget γ r b ∗ Library.Mini.localView.own γ r x ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Mini.budget γ r b.record)

Theseus.Library.Mini.planDeclaration {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.PlanDeclaration p Library.Mini.concretePlan

Theseus.Library.Mini.localDeclaration {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.LocalDeclaration p Library.Mini.localView Library.Mini.concretePlan

Theseus.Library.Mini.localDestructor {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.LocalDestructor p Library.Mini.localView Library.Mini.concretePlan

Theseus.Library.Mini.locals {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Locals p Library.Mini.concrete Library.Mini.localView Library.Mini.concretePlan

Theseus.Library.Mini.State.Borrow.storage {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item}
  (hit : q.Borrow i x) (a : Int) : q.SameStorage (q.replace i x a)

Theseus.Library.Mini.State.Borrow.apart {q : Library.Mini.State} {i j : Nat} {x y : Library.Mini.Item}
  (hit : q.Borrow i x) (other : q.Borrow j y) (sep : Library.Mini.separated q.items) (ne : i ≠ j) (k : Nat) :
  x.owns k → ¬y.owns k

Theseus.Library.Mini.State.SameStorage.refl (q : Library.Mini.State) : q.SameStorage q

Theseus.Library.Mini.State.SameStorage.trans {q u v : Library.Mini.State} (h : q.SameStorage u) (g : u.SameStorage v) :
  q.SameStorage v

Theseus.Library.Mini.State.SameStorage.size {q u : Library.Mini.State} (h : q.SameStorage u) : u.size = q.size

Theseus.Library.Mini.State.SameStorage.slots_eq {q u : Library.Mini.State} (h : q.SameStorage u) :
  Library.Mini.slots u.items u.cap = Library.Mini.slots q.items q.cap

Theseus.Library.Mini.State.SameStorage.sep {q u : Library.Mini.State} (h : q.SameStorage u)
  (ok : Library.Mini.separated q.items) : Library.Mini.separated u.items

Theseus.Library.Mini.State.SameStorage.inside_eq {q u : Library.Mini.State} (h : q.SameStorage u) :
  Library.Mini.inside u.items = Library.Mini.inside q.items

Theseus.Library.Mini.State.SameStorage.dynamic {q u : Library.Mini.State} (h : q.SameStorage u) : u.dynamic = q.dynamic

Theseus.Library.Mini.State.SameStorage.owns {q u : Library.Mini.State} (h : q.SameStorage u) (s : Library.Mini.Site) :
  u.owns s = q.owns s

Theseus.Library.Mini.State.SameStorage.touches {q u : Library.Mini.State} (h : q.SameStorage u)
  (s : Library.Mini.Site) : u.touches s = q.touches s

Theseus.Library.Mini.State.SameStorage.events {q u : Library.Mini.State} (h : q.SameStorage u) :
  Library.Mini.releases u.items = Library.Mini.releases q.items

Theseus.Library.Mini.State.SameStorage.counts {q u : Library.Mini.State} (h : q.SameStorage u)
  (b : Library.Mini.Budget) : Library.Mini.counted b u.items = Library.Mini.counted b q.items
```

## Growth and in-place push with aliasing

```lean
Theseus.Library.Mini.Push.available {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {k : Code}
  {stack vs : Stack} {γ : Iris.GName} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 9 ≤ 2 ^ 31)
  (space : q.size < q.cap) :
  Logic.Indexed.Rule γ p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m) m
    (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Push.inCapacity Library.Mini.concrete Library.Mini.concretePlan γ m s q x b)

Theseus.Library.Mini.Push.size {m : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} :
  (Library.Mini.Push.body m s x).blocks.size = m.blocks.size + 1

Theseus.Library.Mini.Push.inside {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  (h : Library.Mini.Ready m s q) : Library.Mini.Inside (Library.Mini.Push.body m s x) s q

Theseus.Library.Mini.Push.source {m : Memory} {x : Library.Mini.Item} {r : Library.Mini.Plan}
  (borrow : Library.Mini.Tracked.Members m r x) (s : Library.Mini.Site) :
  Library.Mini.Tracked.Members (Library.Mini.Push.body m s x) r x

Theseus.Library.Mini.Push.plan_root {m : Memory} {r : Library.Mini.Plan} (live : Library.Mini.PlanLayout m r)
  (s : Library.Mini.Site) (x : Library.Mini.Item) :
  Library.Root (Library.Mini.Push.body m s x) r.root Library.Mini.planTy

Theseus.Library.Mini.Push.check {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {r : Library.Mini.Plan} {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : Library.Mini.Tracked.Members m r x) (plan : Library.Mini.PlanLayout m r)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m)
    (State.live
      (Instr.exec
          (if (r.root != q.plan.root) = true then Library.Mini.Source.pushThrow "109:25" "109:31" 74 else Stmt.skip) ::
        Instr.exec Library.Mini.Source.pushFast :: Library.Mini.Push.slow k)
      vs (Library.Mini.Push.body m s x))

Theseus.Library.Mini.Push.enter {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : Library.Mini.Tracked.Members m q.plan x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m)
    (State.live
      (Instr.exec
          (if decide (↑q.size < ↑q.cap) = true then Stmt.block [Stmt.eval Library.Mini.Source.pushAppend, Stmt.ret none]
          else Stmt.skip) ::
        Library.Mini.Push.slow k)
      vs (Library.Mini.Push.body m s x))

Theseus.Library.Mini.Push.full {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : Library.Mini.Tracked.Members m q.plan x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (no : ¬q.size < q.cap) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m)
    (State.live
      (Instr.exec
          (if (↑q.size == ↑Library.Mini.limit) = true then Library.Mini.Source.pushThrow "114:23" "114:29" 73
          else Stmt.skip) ::
        (List.map Instr.exec Library.Mini.Source.pushGrowth ++ Library.Mini.Push.tail k))
      vs (Library.Mini.Push.body m s x))

Theseus.Library.Mini.Push.append_call {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack} {stop : State}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : Library.Mini.Tracked.Members m q.plan x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (space : q.size < q.cap) (step : Library.Mini.Push.invoke m s x k vs ≠ stop)
  (path : Logic.To p (Library.Mini.Push.invoke m s x k vs) stop) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m) stop

Theseus.Library.Mini.Push.abort {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {b c : Library.Mini.Budget} {p : Program} {k : Code} {vs : Stack} {γ : Iris.GName} {start : State} {d : Nat}
  {code : Int} (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (failed :
    Library.Mini.Append.unwind p start (Library.Mini.Push.branch m s x) s q c d code (Library.Mini.Push.fast k) vs) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q c (d + 1) code)

Theseus.Library.Mini.Push.finish {m out : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} {p : Program}
  {k : Code} {vs : Stack}
  (frame : Library.Method.Returning m out.leave Library.Mini.cls s.loc (Library.Mini.Push.arg x))
  (empty : out.actions = []) :
  Logic.To p (State.live (Library.Mini.Push.fast k) (Value.unit :: vs) out)
    (State.live k (Value.unit :: vs) (Library.Method.restored m out.leave))

Theseus.Library.Mini.Push.returned {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {c : Library.Mini.Budget} {p : Program} {k : Code} {vs : Stack} {start : State}
  (h : Library.Mini.Ready m s q) (run : Logic.To p start (State.live (Library.Mini.Push.fast k) (Value.unit :: vs) out))
  (step : Library.Added (Library.Mini.Push.branch m s x) out 7 (q.touches s) (Library.Mini.Push.newItem m x).owns)
  (after : Library.Mini.Ready out s (q.push (Library.Mini.Push.newItem m x)))
  (charged : Library.Mini.PlanAt out q.plan c) :
  ∃ final,
    Logic.To p start (State.live k (Value.unit :: vs) final) ∧
      Library.Added m final 8 (q.touches s) (Library.Mini.Push.newItem m x).owns ∧
        Library.Mini.Ready final s (q.push (Library.Mini.Push.newItem m x)) ∧ Library.Mini.PlanAt final q.plan c

Theseus.Library.Mini.Push.prepare {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (borrow : Library.Mini.Tracked.Members m q.plan x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) (no : ¬q.size < q.cap) (le : q.size < Library.Mini.limit) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m)
    (State.live (Instr.eval Library.Mini.Source.pushCall :: Instr.drop :: Library.Mini.Push.tail k) vs
      (Library.Mini.Push.table m s x (Library.Mini.Push.next q)))

Theseus.Library.Mini.Push.leaves {m out : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} {n : Nat}
  (intact : Library.Mini.Wrapper.Intact m (Library.Mini.Push.table m s x n) out) :
  out.actions = [] ∧ out.leave.actions = [] ∧ out.leave.leave = Library.Mini.Wrapper.close m out

Theseus.Library.Mini.Push.cleanup {p : Program} {m : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} {n : Nat}
  {k : Code} {vs : Stack} :
  Library.Mini.Wrapper.Cleanup p m (Library.Mini.Push.table m s x n) (Library.Mini.Push.tail k) k vs

Theseus.Library.Mini.Push.local_size {m : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} :
  (Library.Mini.Push.localSite m s x).blocks.size = m.blocks.size + 1

Theseus.Library.Mini.Push.nonzero {m : Memory} {s : Library.Mini.Site} {x : Library.Mini.Item} :
  (Library.Mini.Push.localSite m s x).blocks.size ≠ 0

Theseus.Library.Mini.Push.frame {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {b : Block} (h : Library.Mini.Ready m s q) :
  Library.Mini.Wrapper.Frame m ((Library.Mini.Push.localSite m s x).install b)

Theseus.Library.Mini.Push.view {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {x : Library.Mini.Item}
  {b : Block} (h : Library.Mini.Ready m s q) : Library.Mini.Inside ((Library.Mini.Push.localSite m s x).install b) s q

Theseus.Library.Mini.Push.double {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} (h : Library.Mini.Ready m s q) (le : q.size < Library.Mini.limit)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.Exec p Library.Mini.Source.pushNext (Library.Mini.Push.body m s x) (Library.Mini.Push.table m s x (2 * q.size))

Theseus.Library.Mini.Push.one {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {n : Nat} (h : Library.Mini.Ready m s q) :
  Logic.Exec p Library.Mini.Source.pushOne (Library.Mini.Push.table m s x n)
    (Library.Mini.Push.table m s x (if n = 0 then 1 else n))

Theseus.Library.Mini.Push.clamp {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {n : Nat} (h : Library.Mini.Ready m s q) :
  Logic.Exec p Library.Mini.Source.pushClamp (Library.Mini.Push.table m s x n)
    (Library.Mini.Push.table m s x (min Library.Mini.limit n))

Theseus.Library.Mini.Push.deny {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {p : Program} {k : Code}
  {vs : Stack} (h : Library.Mini.Ready m s q) (x : Library.Mini.Item) (pos lit : String) (code : Int)
  (ok : Logic.Fits code) (ss : List Stmt) (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p
    (State.live
      (Instr.exec (Library.Mini.Source.pushThrow pos lit code) :: (List.map Instr.exec ss ++ Library.Mini.Push.tail k))
      vs (Library.Mini.Push.body m s x))
    (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 1)) :: k) vs
      (Library.Dynamic.install (Library.Method.padded m 1) (Library.Dynamic.Rollback.errorBlock code)))

Theseus.Library.Mini.Push.excessive {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {p : Program} {i : Info} {order : List Nat} {k : Code}
  {stack vs : Stack} {γ : Iris.GName} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (borrow : Library.Mini.Tracked.Members m q.plan x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 2 ≤ 2 ^ 31)
  (huge : q.size = Library.Mini.limit) :
  Logic.Indexed.Rule γ p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m) m
    (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q b 1 73)

Theseus.Library.Mini.Push.mismatch {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Push.Mismatch p Library.Mini.concrete Library.Mini.concretePlan Library.Mini.Tracked.Members

Theseus.Library.Mini.Push.growth {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {x : Library.Mini.Item} {b : Library.Mini.Budget} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {γ : Iris.GName} (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal) (guarded : m.blocks[0]? = some none)
  (input : Library.Mini.Append.Input Library.Mini.Tracked.Members m s q x)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc x.loc], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) (full : ¬q.size < q.cap) (le : q.size < Library.Mini.limit) :
  Logic.Indexed.Rule γ p (State.live (Instr.invoke i Library.Mini.pushName order :: k) stack m) m
    (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Grow.post Library.Mini.concrete Library.Mini.concretePlan γ m s q b (Library.Mini.Push.next q)
      (some x) 2)

Theseus.Library.Mini.Push.implementation {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Push.Spec p Library.Mini.concrete Library.Mini.concretePlan Library.Mini.Tracked.Members

Theseus.Library.Mini.Source.push_def {p : Program} (link : Header.Linked Library.Mini.library p) :
  List.find? (fun x => x.name == Library.Mini.pushName) p.funcs = some Library.Mini.Source.push

Theseus.Library.Mini.throw_int {p : Program} {mid : Memory} {d : Nat} {code : Int} {k : Code} {vs : Stack} {e : Expr}
  {i : Info} (arg : Logic.Eval p e mid (Value.num code) mid) (ty : e.info.ty = Ty.int) (rt : mid.constantFloor = none)
  (size : mid.blocks.size = d) (room : d < 2 ^ 31) (safe : escapesCleanup (Library.Catch.object d) k = false) :
  Logic.To p (State.live (Instr.eval (Expr.raise i (some e)) :: k) vs mid)
    (State.live (Instr.propagate (Library.Catch.object d) :: k) vs
      (Library.Dynamic.install mid (Library.Dynamic.Rollback.errorBlock code)))

Theseus.Library.Mini.Grow.RolledBack.throw {m mid : Memory} {d : Nat} {code : Int} {r : Library.Mini.Plan}
  (step : Logic.Indexed.Changes m mid d r.owns) :
  Library.Mini.Grow.RolledBack m (Library.Dynamic.install mid (Library.Dynamic.Rollback.errorBlock code)) r (d + 1)
    (m.blocks.size + d) code

Theseus.Library.Mini.rejected_rule {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b c : Library.Mini.Budget} {d : Nat} {code : Int} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName}
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (run :
    Logic.To p start
      (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + d)) :: k) vs
        (Library.Dynamic.install mid (Library.Dynamic.Rollback.errorBlock code))))
  (step : Logic.Indexed.Changes m mid d q.plan.owns) (after : Library.Mini.Ready mid s q)
  (charged : Library.Mini.PlanAt mid q.plan c) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q c d code)

Theseus.Library.Mini.reject_unchanged {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {d : Nat} {code : Int} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName}
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (run :
    Logic.To p start
      (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + d)) :: k) vs
        (Library.Dynamic.install (Library.Method.padded m d) (Library.Dynamic.Rollback.errorBlock code)))) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q b d code)
```

## Reservation with moves and exception rollback

```lean
Theseus.Library.Mini.Relocate.Frontier.extend {m mid out : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (a : Library.Mini.Relocate.Frontier m mid s q u n b) (lt : u.size < q.size)
  (ok : (Library.Mini.Relocate.pay b (u.size + 1)).allocations ≠ 0)
  (change : Library.Added mid out 6 (u.touches (Library.Mini.Relocate.site m)) (Library.Mini.Relocate.zero mid).owns)
  (tmp : Library.Mini.Ready out (Library.Mini.Relocate.site m) (u.push (Library.Mini.Relocate.zero mid)))
  (plan :
    Library.Mini.PlanAt out q.plan ((Library.Mini.Relocate.pay b (u.size + 1)).spend Library.Mini.Charge.allocation)) :
  Library.Mini.Relocate.Frontier m out s q (u.push (Library.Mini.Relocate.zero mid)) n b

Theseus.Library.Mini.Relocate.Preallocated.lead {p : Program} {m : Memory} {s : Library.Mini.Site}
  {q : Library.Mini.State} {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} {start nextState : State}
  (run : Library.Mini.Relocate.Preallocated p nextState m s q n b k vs) (enter : Logic.To p start nextState) :
  Library.Mini.Relocate.Preallocated p start m s q n b k vs

Theseus.Library.Mini.Relocate.allocate {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (a : Library.Mini.Relocate.Frontier m mid s q u n b) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 + 6 * q.size ≤ 2 ^ 31) :
  Library.Mini.Relocate.Preallocated p (State.live (Library.Mini.Relocate.allocTest ++ k) vs mid) m s q n b k vs

Theseus.Library.Mini.Relocate.Frame.destination {p : Program} {m : Memory} {q u : Library.Mini.State}
  {s t : Library.Mini.Site} {j i : Nat} {b : Library.Mini.Budget} {y : Library.Mini.Item}
  (f : Library.Mini.Relocate.Frame m s q t u j i b) (dst : u.Borrow i y) :
  Logic.Eval p Library.Mini.Relocate.destination m.enter (Value.loc y.loc) m.enter

Theseus.Library.Mini.Relocate.Frame.donor {p : Program} {m : Memory} {q u : Library.Mini.State}
  {s t : Library.Mini.Site} {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item}
  (f : Library.Mini.Relocate.Frame m s q t u j i b) (src : q.Borrow i x) :
  Logic.Eval p Library.Mini.Relocate.donor (Library.Mini.Relocate.first m y) (Value.loc x.loc)
    (Library.Mini.Relocate.first m y)

Theseus.Library.Mini.Relocate.Frame.bind {p : Program} {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item} {k : Code} {vs : Stack}
  (f : Library.Mini.Relocate.Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y) :
  Logic.To p (State.live (Instr.exec Library.Mini.Relocate.body :: k) vs m)
    (State.live
      (Instr.exec Library.Mini.Relocate.assignment :: Instr.exec Library.Mini.Relocate.advance :: Instr.leave :: k) vs
      (Library.Mini.Relocate.aliases m y x))

Theseus.Library.Mini.Relocate.Frame.transfer {p : Program} {m : Memory} {q u : Library.Mini.State}
  {s t : Library.Mini.Site} {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Frame m s q t u j i b) (src : q.Borrow i x)
  (dst : u.Borrow i y) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.exec Library.Mini.Relocate.body :: k) vs m)
        (State.live (Instr.exec Library.Mini.Relocate.advance :: Instr.leave :: k) vs out) ∧
      Logic.Indexed.Changes (Library.Mini.Relocate.aliases m y x) out 1 (Library.Mini.Tracked.Transfer.writes y x) ∧
        Library.Mini.ItemAt out u.plan (Library.Mini.Tracked.changed y x.value) ∧
          Library.Mini.ItemAt out q.plan (Library.Mini.Tracked.changed x 0)

Theseus.Library.Mini.Relocate.Pair.guard {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Pair m s q t u b) :
  Logic.Eval p Library.Mini.Relocate.allocationTest m (boolean (decide (u.size < q.size))) m

Theseus.Library.Mini.Relocate.Pair.enter {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} (f : Library.Mini.Relocate.Pair m s q t u b) :
  Logic.To p (State.live (Instr.exec Library.Mini.Relocate.allocateBody :: Library.Mini.Relocate.allocAgain :: k) vs m)
    (State.live
      (Instr.invoke (Library.Mini.Source.info "132:7" Ty.void) Library.Mini.allocationName [0] ::
        Library.Mini.Relocate.restCode k)
      (Value.ptr q.plan.loc :: vs) m.enter)

Theseus.Library.Mini.Relocate.Pair.stop {p : Program} {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Relocate.Pair m s q t u b) (denied : b.allocations = 0) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.exec Library.Mini.Relocate.allocateBody :: Library.Mini.Relocate.allocAgain :: k) vs m)
    (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 1)) :: Library.Mini.Relocate.allocAgain :: k) vs
      (Library.Mini.Relocate.error m))

Theseus.Library.Mini.Relocate.Pair.paid {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Pair m s q t u b) :
  Library.Mini.PlanAt (Library.Mini.Relocate.charged m q b) q.plan (b.spend Library.Mini.Charge.allocation) ∧
    Logic.Indexed.Changes m (Library.Mini.Relocate.charged m q b) 1 q.plan.owns

Theseus.Library.Mini.Relocate.Pair.charge {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Pair m s q t u b) (ok : b.allocations ≠ 0)
  (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.exec Library.Mini.Relocate.allocateBody :: Library.Mini.Relocate.allocAgain :: k) vs m)
    (State.live
      (Instr.exec Library.Mini.Relocate.install ::
        Instr.exec Library.Mini.Relocate.increase :: Instr.leave :: Library.Mini.Relocate.allocAgain :: k)
      vs (Library.Mini.Relocate.charged m.enter q b))

Theseus.Library.Mini.Relocate.Pair.block {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Pair m s q t u b) : Library.Mini.Relocate.Pair m.enter s q t u b

Theseus.Library.Mini.Relocate.Moved.size {m mid out : Memory} {s : Library.Mini.Site} {q u v w : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (z : Library.Mini.Relocate.Moved m mid out s q u v w n b) :
  out.blocks.size = m.blocks.size + (10 + 7 * q.size)

Theseus.Library.Mini.Relocate.Moved.earlier {m mid out : Memory} {s : Library.Mini.Site} {q u v w : Library.Mini.State}
  {b : Library.Mini.Budget} {n j : Nat} (z : Library.Mini.Relocate.Moved m mid out s q u v w n b)
  (lt : j < m.blocks.size) (no : ¬q.touches s j) : out.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Relocate.Moved.holes {m mid out : Memory} {s : Library.Mini.Site} {q u v w : Library.Mini.State}
  {b : Library.Mini.Budget} {n j : Nat} (z : Library.Mini.Relocate.Moved m mid out s q u v w n b)
  (lo : m.blocks.size ≤ j) (hi : j < out.blocks.size) (unused : ¬w.dynamic j)
  (away : ¬Library.Mini.Transfer.Commit.locals (Library.Mini.Relocate.site m) mid.blocks.size j) :
  out.blocks[j]? = some none

Theseus.Library.Mini.Relocate.Moved.publish {p : Program} {m mid out : Memory} {s : Library.Mini.Site}
  {q u v w : Library.Mini.State} {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (z : Library.Mini.Relocate.Moved m mid out s q u v w n b)
  (ordinary : Logic.Object.Ordinary k) (room : out.blocks.size + 2 * q.size + 4 ≤ 2 ^ 31) :
  ∃ last,
    Logic.Segment p (State.live (Library.Mini.Relocate.publishCode k) vs out)
        (State.live (Instr.expire :: Library.Mini.Relocate.exit k) vs last)
        (Library.Mini.releases q.items ++ [(Library.Mini.Relocate.site m).entry]) ∧
      Library.Mini.Relocate.Published m mid out last s q n ∧
        Library.Mini.Ready last s w ∧
          Library.Mini.PlanAt last q.plan (Library.Mini.counted (Library.Mini.Relocate.pay b (q.size + 1)) q.items)

Theseus.Library.Mini.Relocate.Published.expire {p : Program} {m mid out last : Memory} {s : Library.Mini.Site}
  {q : Library.Mini.State} {n : Nat} {k : Code} {vs : Stack}
  (done : Library.Mini.Relocate.Published m mid out last s q n) :
  Logic.To p (State.live (Instr.expire :: k) vs last) (State.live k vs (Library.Mini.Relocate.strip m last))

Theseus.Library.Mini.Relocate.Published.completed {m mid out last : Memory} {s : Library.Mini.Site}
  {q u v w : Library.Mini.State} {b : Library.Mini.Budget} {n : Nat}
  (done : Library.Mini.Relocate.Published m mid out last s q n)
  (z : Library.Mini.Relocate.Moved m mid out s q u v w n b) (ready : Library.Mini.Ready last s w) :
  Library.Mini.Grow.Completed m (Library.Mini.Relocate.strip m last) s q w (14 + 9 * q.size)

Theseus.Library.Mini.Relocate.error_prior {mid : Memory} {j : Nat} (lt : j < mid.blocks.size) :
  (Library.Mini.Relocate.error mid).blocks[j]? = mid.blocks[j]?

Theseus.Library.Mini.Relocate.error_size (mid : Memory) :
  (Library.Mini.Relocate.error mid).blocks.size = mid.blocks.size + 2

Theseus.Library.Mini.Relocate.error_last (mid : Memory) :
  (Library.Mini.Relocate.error mid).blocks[mid.blocks.size + 1]? = some (some (Library.Dynamic.Rollback.errorBlock 71))

Theseus.Library.Mini.Relocate.only_temp {mid : Memory} {t : Library.Mini.Site} {u : Library.Mini.State} {sc : Scope}
  {more : List Scope} (scope : mid.scopes = sc :: more) (owned : sc.owned = [t.root])
  (exits : sc.exits = [(Library.Mini.dtorName, Value.loc t.loc)]) (h : Library.Mini.Ready mid t u) :
  mid.actions = [(Library.Mini.dtorName, Value.loc t.loc)]

Theseus.Library.Mini.Relocate.expire_temp {p : Program} {out : Memory} {j : Nat} {k : Code} {vs : Stack} {sc : Scope}
  {more : List Scope} (scope : out.scopes = sc :: more) (owned : sc.owned = [j]) (dead : out.blocks[j]? = some none) :
  Logic.To p (State.live (Instr.expire :: k) vs out) (State.live k vs { blocks := out.blocks, scopes := more })

Theseus.Library.Mini.Relocate.Frontier.drop {p : Program} {m mid : Memory} {s : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (a : Library.Mini.Relocate.Frontier m mid s q u n b)
  (room : mid.blocks.size + 2 + 2 * u.size + 2 ≤ 2 ^ 31) :
  have ex := Library.Catch.object (mid.blocks.size + 1);
  ∃ out,
    Logic.Segment p
        (State.live (Instr.propagate ex :: Library.Mini.Relocate.allocAgain :: Library.Mini.Relocate.moveCode k) vs
          (Library.Mini.Relocate.error mid))
        (State.live (Instr.propagate ex :: Library.Mini.Relocate.exit k) vs (Library.Mini.Relocate.strip m out))
        ((Library.Mini.Relocate.site m).entry :: Library.Mini.releases u.items) ∧
      Library.Mini.Relocate.Drop m mid out u ∧
        Library.Mini.PlanAt (Library.Mini.Relocate.strip m out) q.plan
          (Library.Mini.counted (Library.Mini.Relocate.pay b (u.size + 1)) u.items)

Theseus.Library.Mini.Relocate.wrapper {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Nat}
  (h : Library.Mini.Ready m s q) : Library.Mini.Wrapper.Frame m (Library.Mini.Relocate.frame m s n)

Theseus.Library.Mini.Relocate.base {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) : Library.Mini.Relocate.Base (Library.Mini.Relocate.frame m s n) s q b

Theseus.Library.Mini.Relocate.args {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  (h : Library.Mini.Ready m s q) (n : Nat) :
  have g := Library.Mini.Relocate.temp (Library.Mini.Relocate.frame m s n) q n;
  Logic.Eval p
      (Library.Mini.Source.deref "130:20" Library.Mini.planTy
        (Library.Mini.Source.load "130:21" Library.Mini.Source.plan))
      g.f.destination (Value.loc q.plan.loc) g.f.destination ∧
    Logic.Eval p (Library.Mini.Source.readVar "130:27" "d29") g.f.destination (Value.num ↑n) g.f.destination

Theseus.Library.Mini.Relocate.enter {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {n : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (gt : q.cap < n) (le : n ≤ Library.Mini.limit)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.reserveMoveName order :: k) stack m)
    (State.live (Instr.exec Library.Mini.Relocate.temporary :: Library.Mini.Relocate.allocationCode k) vs
      (Library.Mini.Relocate.frame m s n).enter)

Theseus.Library.Mini.Relocate.preallocate {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (gt : q.cap < n) (le : n ≤ Library.Mini.limit)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 11 + 6 * q.size ≤ 2 ^ 31) :
  Library.Mini.Relocate.Preallocated p (State.live (Instr.invoke i Library.Mini.reserveMoveName order :: k) stack m)
    (Library.Mini.Relocate.frame m s n) s q n b (Library.Mini.Relocate.moveCode k) vs

Theseus.Library.Mini.Relocate.leave {m out : Memory} {s : Library.Mini.Site} {n : Nat}
  (intact : Library.Mini.Wrapper.Intact m (Library.Mini.Relocate.frame m s n) out) :
  out.actions = [] ∧ out.leave = Library.Mini.Wrapper.close m out

Theseus.Library.Mini.Relocate.finish {p : Program} {m out : Memory} {s : Library.Mini.Site} {n : Nat} {k : Code}
  {vs : Stack} (intact : Library.Mini.Wrapper.Intact m (Library.Mini.Relocate.frame m s n) out) :
  Logic.To p (State.live (Library.Mini.Relocate.exit k) vs out)
    (State.live k (Value.unit :: vs) (Library.Mini.Wrapper.close m out))

Theseus.Library.Mini.Relocate.unwind {p : Program} {m out : Memory} {s : Library.Mini.Site} {n : Nat} {k : Code}
  {vs : Stack} {ex : ExceptionObject} (intact : Library.Mini.Wrapper.Intact m (Library.Mini.Relocate.frame m s n) out) :
  Logic.To p (State.live (Instr.propagate ex :: Library.Mini.Relocate.exit k) vs out)
    (State.live (Instr.propagate ex :: k) vs (Library.Mini.Wrapper.close m out))

Theseus.Library.Mini.Relocate.failed_table {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Base m s q b) (n : Nat) :
  have out := (Library.Mini.Relocate.temp m q n).exception;
  Library.Mini.Grow.RolledBack m out q.plan 9 (m.blocks.size + 8) 71 ∧
    Library.Mini.Ready out s q ∧ Library.Mini.PlanAt out q.plan b

Theseus.Library.Mini.Relocate.no_table {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (denied : b.allocations = 0) (gt : q.cap < n) (le : n ≤ Library.Mini.limit)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 11 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p (State.live (Instr.invoke i Library.Mini.reserveMoveName order :: k) stack m)
        (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 10)) :: k) vs out) ∧
      Library.Mini.Grow.RolledBack m out q.plan 11 (m.blocks.size + 10) 71 ∧
        Library.Mini.Ready out s q ∧ Library.Mini.PlanAt out q.plan b

Theseus.Library.Mini.Relocate.Prefix.start (q u : Library.Mini.State) : Library.Mini.Relocate.Prefix q.contents q u 0

Theseus.Library.Mini.Relocate.take {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} (hit : q.Borrow i x)
  (a : Int) : List.take (i + 1) (q.replace i x a).contents = List.take i q.contents ++ [a]

Theseus.Library.Mini.Relocate.Prefix.step {q u : Library.Mini.State} {i : Nat} {x y : Library.Mini.Item} {xs : List Int}
  (h : Library.Mini.Relocate.Prefix xs q u i) (src : q.Borrow i x) (dst : u.Borrow i y) :
  Library.Mini.Relocate.Prefix xs (q.replace i x 0) (u.replace i y x.value) (i + 1)

Theseus.Library.Mini.Relocate.Prefix.finish {q u : Library.Mini.State} {i : Nat} {xs : List Int}
  (h : Library.Mini.Relocate.Prefix xs q u i) (len : u.size = q.size) (done : i = q.size) :
  u.contents = xs ∧ q.contents = List.replicate i 0

Theseus.Library.Mini.Relocate.Frame.distinct {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item} (f : Library.Mini.Relocate.Frame m s q t u j i b)
  (src : q.Borrow i x) (dst : u.Borrow i y) (k : Nat) (ky : y.owns k) (kx : x.owns k) : False

Theseus.Library.Mini.Relocate.Frame.plan_free {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Frame m s q t u j i b) (k : Nat)
  (pl : q.plan.owns k) : ¬Library.Mini.Relocate.writes q u j k

Theseus.Library.Mini.Relocate.Frame.guard_eval {p : Program} {m : Memory} {q u : Library.Mini.State}
  {s t : Library.Mini.Site} {j i : Nat} {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Frame m s q t u j i b) :
  Logic.Eval p Library.Mini.Relocate.guard m (boolean (decide (i < q.size))) m

Theseus.Library.Mini.Relocate.pay_zero (b : Library.Mini.Budget) : Library.Mini.Relocate.pay b 0 = b

Theseus.Library.Mini.Relocate.pay_next {n : Nat} {b : Library.Mini.Budget} (ok : Library.Mini.Relocate.Enough b n) :
  (Library.Mini.Relocate.pay b n).spend Library.Mini.Charge.allocation = Library.Mini.Relocate.pay b (n + 1)

Theseus.Library.Mini.Relocate.pay_first {b : Library.Mini.Budget} (ok : b.allocations ≠ 0) :
  b.spend Library.Mini.Charge.allocation = Library.Mini.Relocate.pay b 1

Theseus.Library.Mini.Relocate.next_iff {n : Nat} {b : Library.Mini.Budget} (ok : Library.Mini.Relocate.Enough b n) :
  (Library.Mini.Relocate.pay b (n + 1)).allocations ≠ 0 ↔ Library.Mini.Relocate.Enough b (n + 1)

Theseus.Library.Mini.Relocate.seed_of {m mid : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Nat}
  {b : Library.Mini.Budget} (h : Library.Mini.Relocate.Base m s q b) (ok : b.allocations ≠ 0) (pos : 0 < n)
  (space : q.size ≤ n) (c : (Library.Mini.Relocate.temp m q n).Created mid)
  (tmp : Library.Mini.Ready mid (Library.Mini.Relocate.site m) (Library.Mini.Relocate.temp m q n).state)
  (paid : Library.Mini.PlanAt mid q.plan (Library.Mini.Relocate.pay b 1)) :
  Library.Mini.Relocate.Frontier m mid s q (Library.Mini.Relocate.temp m q n).state n b

Theseus.Library.Mini.Relocate.seed {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Nat}
  {b : Library.Mini.Budget} (h : Library.Mini.Relocate.Base m s q b) (ok : b.allocations ≠ 0) (pos : 0 < n)
  (le : n ≤ Library.Mini.limit) (space : q.size ≤ n) :
  have g := Library.Mini.Relocate.temp m q n;
  Library.Mini.Relocate.Frontier m (g.result b) s q g.state n b

Theseus.Library.Mini.Relocate.Frontier.size {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {n : Nat} {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Frontier m mid s q u n b) :
  mid.blocks.size = m.blocks.size + (9 + 6 * u.size)

Theseus.Library.Mini.Relocate.Frontier.apart {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {n : Nat} {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Frontier m mid s q u n b) (r : Nat)
  (hit : q.owns s r) : ¬u.owns (Library.Mini.Relocate.site m) r

Theseus.Library.Mini.Relocate.Frontier.earlier {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {n j : Nat} {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Frontier m mid s q u n b) (lt : j < m.blocks.size)
  (free : ¬q.plan.owns j) : mid.blocks[j]? = m.blocks[j]?

Theseus.Library.Mini.Relocate.Frontier.old {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State} {n : Nat}
  {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Frontier m mid s q u n b) : Library.Mini.Ready mid s q

Theseus.Library.Mini.Relocate.Frontier.pair {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {n : Nat} {b : Library.Mini.Budget} (a : Library.Mini.Relocate.Frontier m mid s q u n b) :
  Library.Mini.Relocate.Pair mid s q (Library.Mini.Relocate.site m) u (Library.Mini.Relocate.pay b (u.size + 1))

Theseus.Library.Mini.Relocate.owned (m : Memory) (q : Library.Mini.State) (n j : Nat) :
  (Library.Mini.Relocate.indexed m q n j).owned = [j, (Library.Mini.Relocate.site m).root]

Theseus.Library.Mini.Relocate.begin_size {m mid : Memory} {q : Library.Mini.State} {n : Nat} :
  (Library.Mini.Relocate.beginMove m mid q n).blocks.size = mid.blocks.size + 1

Theseus.Library.Mini.Relocate.begin_prior {m mid : Memory} {q : Library.Mini.State} {n j : Nat}
  (lt : j < mid.blocks.size) : (Library.Mini.Relocate.beginMove m mid q n).blocks[j]? = mid.blocks[j]?

Theseus.Library.Mini.Relocate.Frontier.declare_index {p : Program} {m mid : Memory} {s : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} {n : Nat} (a : Library.Mini.Relocate.Frontier m mid s q u n b)
  (room : mid.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.Exec p Library.Mini.Relocate.index mid (Library.Mini.Relocate.beginMove m mid q n)

Theseus.Library.Mini.Relocate.Frontier.move_frame {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (a : Library.Mini.Relocate.Frontier m mid s q u n b) (len : u.size = q.size) :
  Library.Mini.Relocate.Frame (Library.Mini.Relocate.beginMove m mid q n) s q (Library.Mini.Relocate.site m) u
    mid.blocks.size 0 (Library.Mini.Relocate.pay b (u.size + 1))

Theseus.Library.Mini.Relocate.move {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (a : Library.Mini.Relocate.Frontier m mid s q u n b) (len : u.size = q.size) (ordinary : Logic.Object.Ordinary k)
  (room : mid.blocks.size + 1 + q.size ≤ 2 ^ 31) :
  ∃ out v w,
    Library.Mini.Relocate.Moved m mid out s q u v w n b ∧
      Logic.To p
        (State.live (Instr.exec Library.Mini.Relocate.index :: Instr.exec Library.Mini.Relocate.loop :: k) vs mid)
        (State.live k vs out)

Theseus.Library.Mini.Relocate.Pair.identity {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Pair m s q t u b) :
  (Library.Mini.Relocate.make m q b).x = Library.Mini.Relocate.zero m

Theseus.Library.Mini.Relocate.Pair.allocate {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Relocate.Pair m s q t u b) (room : m.blocks.size + 6 ≤ 2 ^ 31) :
  Logic.Eval p Library.Mini.Relocate.placeholder (Library.Mini.Relocate.charged m q b).enter
    (Value.ptr (Library.Mini.Relocate.zero m).loc) (Library.Mini.Relocate.make m q b).allocated.enter

Theseus.Library.Mini.Relocate.Pair.before_write {m : Memory} {s t : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Pair m s q t u b) :
  have out := (Library.Mini.Relocate.make m q b).allocated;
  Library.Added m out 6 q.plan.owns (Library.Mini.Relocate.zero m).owns ∧
    Library.Mini.PlanAt out q.plan (b.spend Library.Mini.Charge.allocation) ∧
      Library.Mini.ItemAt out q.plan (Library.Mini.Relocate.zero m)

Theseus.Library.Mini.Relocate.Pair.install_one {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Pair m s q t u b) (space : u.size < u.cap)
  (room : m.blocks.size + 6 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p
        (State.live (Instr.exec Library.Mini.Relocate.install :: Instr.exec Library.Mini.Relocate.increase :: k) vs
          (Library.Mini.Relocate.charged m q b))
        (State.live k vs out) ∧
      Library.Added m out 6 (u.touches t) (Library.Mini.Relocate.zero m).owns ∧
        Library.Mini.Ready out t (u.push (Library.Mini.Relocate.zero m)) ∧
          Library.Mini.PlanAt out q.plan (b.spend Library.Mini.Charge.allocation)

Theseus.Library.Mini.Relocate.allocate_one {p : Program} {m : Memory} {s t : Library.Mini.Site}
  {q u : Library.Mini.State} {b : Library.Mini.Budget} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Pair m s q t u b) (lt : u.size < q.size)
  (ok : b.allocations ≠ 0) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 6 ≤ 2 ^ 31) :
  ∃ out,
    Logic.To p
        (State.live (Instr.exec Library.Mini.Relocate.allocateBody :: Library.Mini.Relocate.allocAgain :: k) vs m)
        (State.live (Library.Mini.Relocate.allocTest ++ k) vs out) ∧
      Library.Added m out 6 (u.touches t) (Library.Mini.Relocate.zero m).owns ∧
        Library.Mini.Ready out t (u.push (Library.Mini.Relocate.zero m)) ∧
          Library.Mini.PlanAt out q.plan (b.spend Library.Mini.Charge.allocation)

Theseus.Library.Mini.Relocate.writes_eq {q u v w : Library.Mini.State} (src : q.SameStorage v) (dst : u.SameStorage w)
  (j : Nat) : Library.Mini.Relocate.writes v w j = Library.Mini.Relocate.writes q u j

Theseus.Library.Mini.Relocate.traverse {p : Program} {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} {xs : List Int} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Frame m s q t u j i b)
  (values : Library.Mini.Relocate.Prefix xs q u i) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + (q.size - i) ≤ 2 ^ 31) :
  ∃ out v w,
    Logic.To p (State.live (Library.Mini.Relocate.test ++ k) vs m) (State.live k vs out) ∧
      Logic.Indexed.Changes m out (q.size - i) (Library.Mini.Relocate.writes q u j) ∧
        q.SameStorage v ∧
          u.SameStorage w ∧
            Library.Mini.Relocate.Frame out s v t w j q.size b ∧ w.contents = xs ∧ v.contents = List.replicate q.size 0

Theseus.Library.Mini.Relocate.move_loop {p : Program} {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j : Nat} {b : Library.Mini.Budget} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (f : Library.Mini.Relocate.Frame m s q t u j 0 b) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + q.size ≤ 2 ^ 31) :
  ∃ out v w,
    Logic.To p (State.live (Instr.exec Library.Mini.Relocate.loop :: k) vs m) (State.live k vs out) ∧
      Logic.Indexed.Changes m out q.size (Library.Mini.Relocate.writes q u j) ∧
        q.SameStorage v ∧
          u.SameStorage w ∧
            Library.Mini.Relocate.Frame out s v t w j q.size b ∧
              w.contents = q.contents ∧ v.contents = List.replicate q.size 0

Theseus.Library.Mini.Relocate.Frontier.rollback {m mid out : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (a : Library.Mini.Relocate.Frontier m mid s q u n b)
  (gone : Library.Mini.Relocate.Drop m mid out u) :
  Library.Mini.Grow.RolledBack m (Library.Mini.Relocate.strip m out) q.plan (13 + 8 * u.size) (mid.blocks.size + 1) 71

Theseus.Library.Mini.Relocate.Frontier.restored {m mid out : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} (a : Library.Mini.Relocate.Frontier m mid s q u n b)
  (gone : Library.Mini.Relocate.Drop m mid out u)
  (plan :
    Library.Mini.PlanAt (Library.Mini.Relocate.strip m out) q.plan
      (Library.Mini.counted (Library.Mini.Relocate.pay b (u.size + 1)) u.items)) :
  Library.Mini.Ready (Library.Mini.Relocate.strip m out) s q

Theseus.Library.Mini.Relocate.site_eq {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Nat}
  (h : Library.Mini.Ready m s q) :
  Library.Mini.Relocate.site (Library.Mini.Relocate.frame m s n) = Library.Mini.Relocate.tempSite m

Theseus.Library.Mini.Relocate.rollback {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (a : Library.Mini.Relocate.Frontier (Library.Mini.Relocate.frame m s n) mid s q u n b)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) :
  have j := m.blocks.size + 12 + 6 * u.size;
  ∃ out,
    Logic.Segment p
        (State.live
          (Instr.propagate (Library.Catch.object (mid.blocks.size + 1)) ::
            Library.Mini.Relocate.allocAgain :: Library.Mini.Relocate.moveCode k)
          vs (Library.Mini.Relocate.error mid))
        (State.live (Instr.propagate (Library.Catch.object j) :: k) vs out)
        ((Library.Mini.Relocate.tempSite m).entry :: Library.Mini.releases u.items) ∧
      Library.Mini.Grow.RolledBack m out q.plan (15 + 8 * u.size) j 71 ∧
        Library.Mini.Ready out s q ∧
          Library.Mini.PlanAt out q.plan (Library.Mini.counted (Library.Mini.Relocate.pay b (u.size + 1)) u.items) ∧
            ((Library.Mini.Relocate.tempSite m).entry :: Library.Mini.releases u.items).Nodup ∧
              ∀ (r : Nat), u.owns (Library.Mini.Relocate.tempSite m) r → out.blocks[r]? = some none

Theseus.Library.Mini.Relocate.table_rule {p : Program} {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName} (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b)
  (path : Logic.To p start (State.live (Instr.propagate (Library.Catch.object (m.blocks.size + 10)) :: k) vs out))
  (step : Library.Mini.Grow.RolledBack m out q.plan 11 (m.blocks.size + 10) 71) (old : Library.Mini.Ready out s q)
  (same : Library.Mini.PlanAt out q.plan b) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q b 10 71)

Theseus.Library.Mini.Relocate.Success.rule {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName}
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b)
  (run : Library.Mini.Relocate.Success p start m s q n b k vs) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Relocate.completed Library.Mini.concrete Library.Mini.concretePlan γ m s q b n)

Theseus.Library.Mini.Relocate.Failure.rule {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {k : Code} {vs : Stack} {start : State} {γ : Iris.GName} (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (run : Library.Mini.Relocate.Failure p start m s q b k vs) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Relocate.failed Library.Mini.concrete Library.Mini.concretePlan γ m s q b)

Theseus.Library.Mini.Relocate.implementation {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Relocate.Spec p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.Relocate.complete {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} {start : State}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Relocate.Frontier (Library.Mini.Relocate.frame m s n) mid s q u n b) (len : u.size = q.size)
  (entry : Logic.To p start (State.live (Library.Mini.Relocate.moveCode k) vs mid)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) : Library.Mini.Relocate.Success p start m s q n b k vs

Theseus.Library.Mini.Relocate.fail {p : Program} {m mid : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs : Stack} {start : State}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q)
  (a : Library.Mini.Relocate.Frontier (Library.Mini.Relocate.frame m s n) mid s q u n b) (lt : u.size < q.size)
  (len : u.size = b.allocations.toNat - 1)
  (entry :
    Logic.To p start
      (State.live
        (Instr.propagate (Library.Catch.object (mid.blocks.size + 1)) ::
          Library.Mini.Relocate.allocAgain :: Library.Mini.Relocate.moveCode k)
        vs (Library.Mini.Relocate.error mid)))
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) : Library.Mini.Relocate.Failure p start m s q b k vs

Theseus.Library.Mini.Relocate.run {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Nat} {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  (link : Header.Linked Library.Mini.library p) (h : Library.Mini.Ready m s q) (budget : Library.Mini.PlanAt m q.plan b)
  (legal : b.Legal) (ok : b.allocations ≠ 0) (gt : q.cap < n) (le : n ≤ Library.Mini.limit)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num ↑n], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) :
  have start := State.live (Instr.invoke i Library.Mini.reserveMoveName order :: k) stack m;
  Library.Mini.Relocate.Enough b q.size ∧ Library.Mini.Relocate.Success p start m s q n b k vs ∨
    ¬Library.Mini.Relocate.Enough b q.size ∧ Library.Mini.Relocate.Failure p start m s q b k vs

Theseus.Library.Mini.Relocate.Frame.increment {p : Program} {m mid : Memory} {q u : Library.Mini.State}
  {s t : Library.Mini.Site} {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item}
  (f : Library.Mini.Relocate.Frame m s q t u j i b) (src : q.Borrow i x) (dst : u.Borrow i y)
  (effect :
    Logic.Indexed.Changes (Library.Mini.Relocate.aliases m y x) mid 1 (Library.Mini.Tracked.Transfer.writes y x)) :
  have out := Library.Mini.Relocate.next mid j i;
  Logic.Exec p Library.Mini.Relocate.advance mid out ∧
    (Logic.Indexed.Changes mid out 0 fun x => j = x) ∧
      Logic.Indexed.Slot out { block := j } (Library.Mini.Relocate.counter (i + 1)) 0 Ty.int Phase.live
        (Value.num ↑(i + 1))

Theseus.Library.Mini.Relocate.Frame.resume {m out : Memory} {q u v w : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} (f : Library.Mini.Relocate.Frame m s q t u j i b) (same : q.SameStorage v)
  (other : u.SameStorage w) (effect : Logic.Indexed.Changes m out 1 (Library.Mini.Relocate.writes q u j))
  (old : Library.Mini.Ready out s v) (tmp : Library.Mini.Ready out t w)
  (slot :
    Logic.Indexed.Slot out { block := j } (Library.Mini.Relocate.counter (i + 1)) 0 Ty.int Phase.live
      (Value.num ↑(i + 1))) :
  Library.Mini.Relocate.Frame out s v t w j (i + 1) b

Theseus.Library.Mini.Relocate.Frame.replace {m mid out : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item} (f : Library.Mini.Relocate.Frame m s q t u j i b)
  (src : q.Borrow i x) (dst : u.Borrow i y)
  (effect :
    Logic.Indexed.Changes (Library.Mini.Relocate.aliases m y x) mid 1 (Library.Mini.Tracked.Transfer.writes y x))
  (held : Library.Mini.ItemAt mid u.plan (Library.Mini.Tracked.changed y x.value))
  (reset : Library.Mini.ItemAt mid q.plan (Library.Mini.Tracked.changed x 0))
  (bump : Logic.Indexed.Changes mid out 0 fun x => j = x)
  (slot :
    Logic.Indexed.Slot out { block := j } (Library.Mini.Relocate.counter (i + 1)) 0 Ty.int Phase.live
      (Value.num ↑(i + 1))) :
  have after := { blocks := out.blocks, scopes := m.scopes };
  Logic.Indexed.Changes m after 1 (Library.Mini.Relocate.writes q u j) ∧
    Library.Mini.Relocate.Frame after s (q.replace i x 0) t (u.replace i y x.value) j (i + 1) b

Theseus.Library.Mini.Relocate.step {p : Program} {m : Memory} {q u : Library.Mini.State} {s t : Library.Mini.Site}
  {j i : Nat} {b : Library.Mini.Budget} {x y : Library.Mini.Item} {k : Code} {vs : Stack}
  (link : Header.Linked Library.Mini.library p) (f : Library.Mini.Relocate.Frame m s q t u j i b) (src : q.Borrow i x)
  (dst : u.Borrow i y) (ordinary : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31) :
  ∃ out,
    Logic.Indexed.Changes m out 1 (Library.Mini.Relocate.writes q u j) ∧
      Library.Mini.Relocate.Frame out s (q.replace i x 0) t (u.replace i y x.value) j (i + 1) b ∧
        Logic.To p (State.live (Instr.exec Library.Mini.Relocate.body :: Library.Mini.Relocate.again :: k) vs m)
          (State.live (Library.Mini.Relocate.test ++ k) vs out)

Theseus.Library.Mini.Relocate.begin_install {p : Program} {m : Memory} {k : Code} {vs : Stack} :
  Logic.To p
    (State.live (Instr.exec Library.Mini.Relocate.install :: Instr.exec Library.Mini.Relocate.increase :: k) vs m)
    (State.live (Instr.eval Library.Mini.Relocate.placeholder :: Library.Mini.Relocate.lhsCode k) vs m.enter)

Theseus.Library.Mini.Relocate.write {p : Program} {m : Memory} {t : Library.Mini.Site} {u : Library.Mini.State}
  {x : Library.Mini.Item} {tab : Block} {k : Code} {vs : Stack} (v : Library.Mini.VectorAt m t u)
  (look : m.lookup "d30" = Except.ok (Value.loc t.loc)) (live : Library.Mini.LiveTable m u.table tab u.items u.cap)
  (space : u.size < u.cap) :
  Logic.To p (State.live (Library.Mini.Relocate.lhsCode k) (Value.ptr x.loc :: vs) m.enter)
    (State.live (Instr.exec Library.Mini.Relocate.increase :: k) vs (Library.Mini.Append.bind m u tab x))

Theseus.Library.Mini.Relocate.increment {p : Program} {m : Memory} {t : Library.Mini.Site} {u : Library.Mini.State}
  {x : Library.Mini.Item} (v : Library.Mini.VectorAt m t u) (look : m.lookup "d30" = Except.ok (Value.loc t.loc))
  (legal : (u.push x).Legal) : Logic.Exec p Library.Mini.Relocate.increase m (Library.Mini.Append.increase m t u x)

Theseus.Library.Mini.Relocate.store {p : Program} {m : Memory} {t : Library.Mini.Site} {u : Library.Mini.State}
  {b : Library.Mini.Budget} {x : Library.Mini.Item} {k : Code} {vs : Stack} (h : Library.Mini.Ready m t u)
  (look : m.lookup "d30" = Except.ok (Value.loc t.loc)) (plan : Library.Mini.PlanAt m u.plan b)
  (item : Library.Mini.ItemAt m u.plan x) (fresh : ∀ (j : Nat), x.owns j → ¬u.touches t j) (space : u.size < u.cap)
  (fits : Logic.Fits x.value) :
  ∃ out,
    Logic.To p (State.live (Library.Mini.Relocate.lhsCode k) (Value.ptr x.loc :: vs) m.enter) (State.live k vs out) ∧
      Logic.Indexed.Changes m out 0 (Library.Mini.Append.targets t u) ∧
        Library.Mini.Ready out t (u.push x) ∧ Library.Mini.PlanAt out u.plan b

Theseus.Library.Mini.State.Borrow.fit {q : Library.Mini.State} {i : Nat} {x : Library.Mini.Item} {a : Int}
  (hit : q.Borrow i x) (legal : q.Legal) (fits : Logic.Fits a) : (q.replace i x a).Legal

Theseus.Library.Mini.State.Borrow.changed {q : Library.Mini.State} {i : Nat} {x y : Library.Mini.Item} {a : Int}
  (hit : q.Borrow i x) (mem : y ∈ (q.replace i x a).items) (sep : Library.Mini.separated q.items) :
  y = Library.Mini.Tracked.changed x a ∨ y ∈ q.items ∧ ∀ (k : Nat), y.owns k → ¬x.owns k

Theseus.Library.Mini.Ready.rebuild {m out : Memory} {s : Library.Mini.Site} {q u : Library.Mini.State}
  (h : Library.Mini.Ready m s q) (same : q.SameStorage u) (ok : u.Legal)
  (items : ∀ (y : Library.Mini.Item), y ∈ u.items → Library.Mini.ItemAt out u.plan y) (rt : out.constantFloor = none)
  (site : ∀ (j : Nat), s.owns j → Library.Mini.Kept m out j)
  (plan : ∀ (j : Nat), q.plan.owns j → Library.Mini.Kept m out j)
  (table : q.cap ≠ 0 → Library.Mini.Kept m out q.table) : Library.Mini.Ready out s u

Theseus.Library.Mini.Ready.replace {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {i : Nat}
  {x : Library.Mini.Item} {a : Int} (h : Library.Mini.Ready m s q) (hit : q.Borrow i x)
  (fresh : Library.Mini.ItemAt out q.plan (Library.Mini.Tracked.changed x a)) (fits : Logic.Fits a)
  (keep : ∀ (j : Nat), q.touches s j → ¬x.owns j → Library.Mini.Kept m out j) :
  Library.Mini.Ready out s (q.replace i x a)
```

## Reservation with copies and wrapper frames

```lean
Theseus.Library.Mini.Reserve.short {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Int} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {γ : Iris.GName}
  (link : Header.Linked Library.Mini.library p) (move : Bool) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (le : n ≤ ↑q.cap)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num n], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live
      (Instr.invoke i (if move = true then Library.Mini.reserveMoveName else Library.Mini.reserveName) order :: k) stack
      m)
    m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Reserve.unchanged Library.Mini.concrete Library.Mini.concretePlan γ m s q b)

Theseus.Library.Mini.Reserve.excessive {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} {n : Int} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {γ : Iris.GName}
  (link : Header.Linked Library.Mini.library p) (move : Bool) (h : Library.Mini.Ready m s q)
  (plan : Library.Mini.PlanAt m q.plan b) (huge : n > ↑Library.Mini.limit)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num n], vs)) (ordinary : Logic.Object.Ordinary k)
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) k = false) (room : m.blocks.size + 3 ≤ 2 ^ 31) :
  Logic.Indexed.Rule γ p
    (State.live
      (Instr.invoke i (if move = true then Library.Mini.reserveMoveName else Library.Mini.reserveName) order :: k) stack
      m)
    m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.rejected Library.Mini.concrete Library.Mini.concretePlan γ m s q b 2 73)

Theseus.Library.Mini.Reserve.frame {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Int} {id : String}
  (h : Library.Mini.Ready m s q) : Library.Mini.Wrapper.Frame m (Library.Mini.Reserve.inner m s id n)

Theseus.Library.Mini.Reserve.receiver {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {n : Int} {id : String} (h : Library.Mini.Ready m s q) (distinct : id ≠ "this") (pos : String) :
  Logic.Eval p (Library.Mini.Source.addr pos Library.Mini.ty (Library.Mini.Source.self pos))
    (Library.Mini.Reserve.inner m s id n) (Value.ptr s.loc) (Library.Mini.Reserve.inner m s id n)

Theseus.Library.Mini.Reserve.value {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State} {n : Int}
  {id : String} (h : Library.Mini.Ready m s q) (pos : String) :
  Logic.Eval p (Library.Mini.Source.readVar pos id) (Library.Mini.Reserve.inner m s id n) (Value.num n)
    (Library.Mini.Reserve.inner m s id n)

Theseus.Library.Mini.Reserve.leaves {m out : Memory} {s : Library.Mini.Site} {n : Int} {id : String}
  (intact : Library.Mini.Wrapper.Intact m (Library.Mini.Reserve.inner m s id n) out) :
  out.actions = [] ∧
    out.leave.actions = [] ∧ out.leave.leave.actions = [] ∧ out.leave.leave.leave = Library.Mini.Wrapper.close m out

Theseus.Library.Mini.Reserve.cleanup {p : Program} {m : Memory} {s : Library.Mini.Site} {n : Int} {id : String}
  {k : Code} {vs : Stack} :
  Library.Mini.Wrapper.Cleanup p m (Library.Mini.Reserve.inner m s id n)
    (Library.Mini.Reserve.tail Library.Mini.reserveName k) k vs

Theseus.Library.Mini.Reserve.prepare {p : Program} {m : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {n : Int} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (small : n ≤ ↑Library.Mini.limit) (grow : n > ↑q.cap)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num n], vs)) (ordinary : Logic.Object.Ordinary k)
  (room : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Mini.reserveName order :: k) stack m)
    (State.live
      (Instr.eval Library.Mini.Source.copyCall :: Instr.drop :: Library.Mini.Reserve.tail Library.Mini.reserveName k) vs
      (Library.Mini.Reserve.inner m s "d28" n))

Theseus.Library.Mini.Reserve.implementation {p : Program} (link : Header.Linked Library.Mini.library p) :
  Library.Mini.Reserve.Spec p Library.Mini.concrete Library.Mini.concretePlan

Theseus.Library.Mini.Wrapper.close_size {m out : Memory} :
  (Library.Mini.Wrapper.close m out).blocks.size = out.blocks.size

Theseus.Library.Mini.Wrapper.close_other {m out : Memory} {j : Nat} (free : j < m.blocks.size ∨ m.blocks.size + 2 ≤ j) :
  (Library.Mini.Wrapper.close m out).blocks[j]? = out.blocks[j]?

Theseus.Library.Mini.Wrapper.close_dead {m out : Memory} {j : Nat} (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size + 2)
  (lt : j < out.blocks.size) : (Library.Mini.Wrapper.close m out).blocks[j]? = some none

Theseus.Library.Mini.Wrapper.close_preserves {m out : Memory} {j : Nat} (dead : out.blocks[j]? = some none) :
  (Library.Mini.Wrapper.close m out).blocks[j]? = some none

Theseus.Library.Mini.Wrapper.Frame.intact {m inner out : Memory} {d : Nat} {W A : Nat → Prop}
  (f : Library.Mini.Wrapper.Frame m inner) (step : Library.Added inner out d W A)
  (contained : ∀ (j : Nat), W j → j < m.blocks.size) : Library.Mini.Wrapper.Intact m inner out

Theseus.Library.Mini.Wrapper.Frame.added {m inner out : Memory} {d : Nat} {W A : Nat → Prop}
  (f : Library.Mini.Wrapper.Frame m inner) (step : Library.Added inner out d W A) :
  Library.Added m (Library.Mini.Wrapper.close m out) (2 + d) W A

Theseus.Library.Mini.Wrapper.close_plan {m out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {b : Library.Mini.Budget} (h : Library.Mini.Ready m s q) (charge : Library.Mini.PlanAt out q.plan b) :
  Library.Mini.PlanAt (Library.Mini.Wrapper.close m out) q.plan b

Theseus.Library.Mini.Wrapper.Frame.rollback {m inner out : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {j d : Nat} {code : Int} (f : Library.Mini.Wrapper.Frame m inner) (h : Library.Mini.Ready m s q)
  (step : Library.Mini.Grow.RolledBack inner out q.plan d j code) (old : Library.Mini.Ready out s q) :
  Library.Mini.Wrapper.Intact m inner out ∧
    Library.Mini.Grow.RolledBack m (Library.Mini.Wrapper.close m out) q.plan (2 + d) j code ∧
      Library.Mini.Ready (Library.Mini.Wrapper.close m out) s q

Theseus.Library.Mini.Wrapper.Frame.success {m inner out : Memory} {s : Library.Mini.Site} {q v : Library.Mini.State}
  {d : Nat} (f : Library.Mini.Wrapper.Frame m inner) (h : Library.Mini.Ready m s q)
  (step : Library.Mini.Grow.Completed inner out s q v d) (next : Library.Mini.Ready out s v) :
  Library.Mini.Wrapper.Intact m inner out ∧
    Library.Mini.Grow.Completed m (Library.Mini.Wrapper.close m out) s q v (2 + d) ∧
      Library.Mini.Ready (Library.Mini.Wrapper.close m out) s v

Theseus.Library.Mini.Wrapper.Frame.input {m inner : Memory} {s : Library.Mini.Site} {q : Library.Mini.State}
  {last : Option Library.Mini.Item} (f : Library.Mini.Wrapper.Frame m inner)
  (src : Library.Mini.Grow.Input Library.Mini.Tracked.Members m s q last) :
  Library.Mini.Grow.Input Library.Mini.Tracked.Members inner s q last

Theseus.Library.Mini.Wrapper.call {p : Program} {start : State} {m inner : Memory} {s : Library.Mini.Site}
  {q : Library.Mini.State} {n : Nat} {last : Option Library.Mini.Item} {b : Library.Mini.Budget} {k rest : Code}
  {vs : Stack} {i : Info} {a x y : Expr} {γ : Iris.GName} (link : Header.Linked Library.Mini.library p)
  (h : Library.Mini.Ready m s q) (plan : Library.Mini.PlanAt m q.plan b) (legal : b.Legal)
  (guarded : m.blocks[0]? = some none) (src : Library.Mini.Grow.Input Library.Mini.Tracked.Members m s q last)
  (pos : 0 < n) (le : n ≤ Library.Mini.limit) (space : Library.Mini.Grow.count q last ≤ n)
  (room : m.blocks.size + 9 * q.size + 26 ≤ 2 ^ 31) (f : Library.Mini.Wrapper.Frame m inner)
  (prepare :
    Logic.To p start
      (State.live (Instr.eval (Expr.call i Library.Mini.growName [a, x, y]) :: Instr.drop :: rest) vs inner))
  (self : Logic.Eval p a inner (Value.ptr s.loc) inner) (cap : Logic.Eval p x inner (Value.num ↑n) inner)
  (ptr : Logic.Eval p y inner (Value.ptr (Library.Mini.Grow.arg last)) inner)
  (ordinary : Logic.Object.Ordinary (Instr.drop :: rest))
  (safe : ∀ (j : Nat), escapesCleanup (Library.Catch.object j) (Instr.drop :: rest) = false)
  (exit : Library.Mini.Wrapper.Cleanup p m inner rest k vs) :
  Logic.Indexed.Rule γ p start m (Library.Mini.usingPlan Library.Mini.concrete Library.Mini.concretePlan γ s q b) k vs
    (Library.Mini.Grow.post Library.Mini.concrete Library.Mini.concretePlan γ m s q b n last 2)
```

## Weighted iteration and mixed ring histories

```lean
Theseus.Library.Ring.Client.callerWeighted {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {file : String}
  (entry : Library.Ring.Client.Entry p file 4 (Library.Ring.Client.Weighted.tail file))
  (method : isMethod p Library.Ring.unequalName = true) (library : Library.Ring.Client.Provided p V A I L) :
  Logic.VerifiedMain p (fun x => x = 50) fun x => False

Theseus.Library.Ring.Client.readAt {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView} {m : Memory}
  {it : Library.Ring.IteratorResult} {s : Library.Ring.Site} {n j : Nat} {xs : List Int} {x : Int} {γ : Iris.GName}
  {k : Code} {vs : Stack} {id : String} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  (api : Library.Ring.IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
  (name : m.lookup id = Except.ok (Value.loc it.site.loc)) (valid : xs[j]? = some x) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 10 ≤ 2 ^ 31) (op atVar : String)
  (next :
    ∀ (out : Memory),
      (Logic.Indexed.Changes m out 10 fun x => False) →
        Logic.Indexed.heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
          Logic.wp p (State.live k (Value.num x :: vs) out) (hist ++ Library.Ring.derefEvents m) Φ) :
  Logic.Indexed.heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
    Logic.wp p (State.live (Instr.eval (Library.Ring.Client.iterRead op atVar id) :: k) vs m) hist Φ

Theseus.Library.Ring.Client.moveNext {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView} {m : Memory}
  {it : Library.Ring.IteratorResult} {s : Library.Ring.Site} {n j : Nat} {xs : List Int} {γ : Iris.GName} {k : Code}
  {vs : Stack} {id : String} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  (api : Library.Ring.IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
  (name : m.lookup id = Except.ok (Value.loc it.site.loc)) (valid : j < xs.length) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 1 ≤ 2 ^ 31) (op atVar : String)
  (next :
    ∀ (out : Memory),
      (Logic.Indexed.Changes m out 1 fun x => x = it.site.index.block) →
        Logic.Indexed.heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc (j + 1) ∗ R ⊢
          Logic.wp p (State.live k vs out) hist Φ) :
  Logic.Indexed.heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Ring.Client.iterAdvance op atVar id) :: k) vs m) hist Φ

Theseus.Library.Ring.IteratorLifetime.extend {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I}
  {m out : Memory} {it : Library.Ring.IteratorResult} (held : L.held it m)
  (keep : ∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) : L.held it out

Theseus.Library.Ring.Client.iterReceiver {p : Program} {I : Library.Ring.IteratorView} {m : Memory}
  {it : Library.Ring.IteratorResult} {id : String} (alive : I.live it.site m)
  (name : m.lookup id = Except.ok (Value.loc it.site.loc)) (op atVar : String) (readonly : Bool) :
  Logic.Eval p (Library.Ring.Client.iterAddress op atVar id readonly) m (Value.ptr it.site.loc) m

Theseus.Library.Ring.Client.closeTemp {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView}
  {L : Library.Ring.IteratorLifetime I} {γ : Iris.GName} {k : Code} {vs : Stack} {hist : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {initial mid : Memory} {tmp : Library.Ring.IteratorResult} {cost : Nat} {a : Addr} {t : Nat}
  (api : Library.Ring.Iterators p V I L) (made : tmp.Constructed initial) (held : L.held tmp mid)
  (change : Logic.Indexed.Changes initial mid cost tmp.owns) (rt : tmp.before.constantFloor = none)
  (next :
    Logic.Indexed.heap γ (Library.Method.padded tmp.before (tmp.dest.cost + cost)) ∗ R ⊢
      Logic.wp p (State.live k vs (Library.Method.padded tmp.before (tmp.dest.cost + cost))) hist Φ) :
  Logic.Indexed.heap γ mid ∗ (I.own tmp.site γ a t ∗ tmp.storage γ) ∗ R ⊢
    Logic.wp p (State.live (Instr.leave :: k) vs mid) hist Φ

Theseus.Library.Ring.Client.compareEnd {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView}
  {L : Library.Ring.IteratorLifetime I} {m : Memory} {it : Library.Ring.IteratorResult} {s : Library.Ring.Site}
  {n j : Nat} {xs : List Int} {γ : Iris.GName} {k : Code} {vs : Stack} {id parent : String} {hist : Logic.Word}
  {Φ : Logic.Post} {R : Logic.Assertion} (api : Library.Ring.Iterators p V I L)
  (method : isMethod p Library.Ring.unequalName = true) (live : V.live s n m) (held : L.held it m)
  (name : m.lookup id = Except.ok (Value.loc it.site.loc)) (ring : m.lookup parent = Except.ok (Value.loc s.loc))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2 ^ 31) (left op right : String)
  (next :
    Logic.Indexed.heap γ (Library.Method.padded m 10) ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
      Logic.wp p (State.live k (boolean (j != xs.length) :: vs) (Library.Method.padded m 10)) hist Φ) :
  Logic.Indexed.heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
    Logic.wp p (State.live (Instr.eval (Library.Ring.Client.iterTest left op right id parent) :: k) vs m) hist Φ

Theseus.Library.Ring.Client.Mixed.advance_eq {n : Nat} {xs ys : List Int} {op : Library.Ring.Client.Mixed.Op}
  (law : Library.Ring.Model.Law n xs op ys) : Library.Ring.Client.Mixed.advance n xs op = ys

Theseus.Library.Ring.Client.Mixed.ordinaryCode {k : Code} (pick : Library.Ring.Client.Mixed.Sources) (pos : String)
  (ops : List Library.Ring.Client.Mixed.Op) (h : Logic.Object.Ordinary k) :
  Logic.Object.Ordinary (List.flatMap (Library.Ring.Client.Mixed.code pick pos) ops ++ k)

Theseus.Library.Ring.Client.Mixed.readCounts {p : Program} {V : Library.Ring.View} {m : Memory} {n : Nat} {k : Code}
  {vs : Stack} {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {xs : List Int}
  (api : Library.Ring.Operations p V) (pos : String) (ops : List Library.Ring.Query)
  (live : V.live (Library.Ring.Client.fresh n).site n m)
  (name : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + ops.length ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m out ops.length fun x => True) →
        Logic.Indexed.heap γ out ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
          Logic.wp p (State.live k (Library.Ring.Client.Mixed.answers n xs.length vs ops) out) h Φ) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.Mixed.calls pos ops ++ k) vs m) hist Φ

Theseus.Library.Ring.Client.Mixed.insert {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n : Nat} {k : Code} {vs : Stack} {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {xs : List Int} {x : Int} {pick : Library.Ring.Client.Mixed.Sources}
  (api : Library.Ring.Operations p V) (recover : Library.Ring.Recover V A) (pos : String)
  (args : Library.Ring.Client.Mixed.sources pick n γ R m) (fit : Logic.Fits x)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (name : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + Library.Ring.Client.Mixed.cost pick n xs (Library.Ring.Model.Op.push x) ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m out (Library.Ring.Client.Mixed.cost pick n xs (Library.Ring.Model.Op.push x)) fun x =>
          True) →
        Logic.Indexed.heap γ out ∗ V.own (Library.Ring.Client.fresh n).site n γ (Library.Ring.Model.window n xs x) ∗ R ⊢
          Logic.wp p (State.live k vs out) h Φ) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Ring.Client.Mixed.pushStmt pick pos x) :: k) vs m) hist Φ

Theseus.Library.Ring.Client.Mixed.invoke {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n : Nat} {k : Code} {vs : Stack}
  {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {xs ys : List Int}
  {op : Library.Ring.Client.Mixed.Op} {pick : Library.Ring.Client.Mixed.Sources} (api : Library.Ring.API p V A I L)
  (recover : Library.Ring.Recover V A) (method : isMethod p Library.Ring.unequalName = true) (pos : String)
  (args : Library.Ring.Client.Mixed.sources pick n γ R m) (fit : Library.Ring.Client.Mixed.admissible op)
  (law : Library.Ring.Model.Law n xs op ys) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m)
  (name : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + Library.Ring.Client.Mixed.cost pick n xs op ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m out (Library.Ring.Client.Mixed.cost pick n xs op) fun x => True) →
        Logic.Indexed.heap γ out ∗ V.own (Library.Ring.Client.fresh n).site n γ ys ∗ R ⊢
          Logic.wp p (State.live k (Library.Ring.Client.Mixed.record vs op) out) h Φ) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.Mixed.code pick pos op ++ k) vs m) hist Φ

Theseus.Library.Ring.Client.Mixed.history {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n : Nat} {k : Code} {vs : Stack}
  {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {xs ys : List Int}
  {ops : List Library.Ring.Client.Mixed.Op} {pick : Library.Ring.Client.Mixed.Sources}
  (api : Library.Ring.API p V A I L) (recover : Library.Ring.Recover V A)
  (method : isMethod p Library.Ring.unequalName = true) (pos : String)
  (args : Library.Ring.Client.Mixed.sources pick n γ R m)
  (fit : ∀ (op : Library.Ring.Client.Mixed.Op), op ∈ ops → Library.Ring.Client.Mixed.admissible op)
  (legal : Library.Ring.Model.Trace (Library.Ring.Model.Law n) xs ops ys)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (name : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + Library.Ring.Client.Mixed.budget pick n xs ops ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (h : Logic.Word),
      V.live (Library.Ring.Client.fresh n).site n out →
        A.held (Library.Ring.Client.fresh n) out →
          (Logic.Indexed.Changes m out (Library.Ring.Client.Mixed.budget pick n xs ops) fun x => True) →
            Logic.Indexed.heap γ out ∗ V.own (Library.Ring.Client.fresh n).site n γ ys ∗ R ⊢
              Logic.wp p (State.live k (List.foldl Library.Ring.Client.Mixed.record vs ops) out) h Φ) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (List.flatMap (Library.Ring.Client.Mixed.code pick pos) ops ++ k) vs m) hist Φ

Theseus.Library.Ring.Client.Mixed.literalSources {m : Memory} {n : Nat} {γ : Iris.GName} {R : Logic.Assertion} :
  Library.Ring.Client.Mixed.sources (fun x => none) n γ R m

Theseus.Library.Ring.Client.Mixed.reuse :
  have ops :=
    [Library.Ring.Model.Op.push 10, Library.Ring.Model.Op.push 20, Library.Ring.Model.Op.iterate [20],
      Library.Ring.Model.Op.pop 20, Library.Ring.Model.Op.counts 0 1, Library.Ring.Model.Op.push 30,
      Library.Ring.Model.Op.front 30, Library.Ring.Model.Op.back 30];
  Library.Ring.Model.Trace (Library.Ring.Model.Law 1) [] ops [30] ∧
    Library.Ring.Client.Mixed.budget (fun x => none) 1 [] ops = 135 ∧
      List.foldl Library.Ring.Client.Mixed.record [] ops =
        [Value.num 30, Value.num 30, Value.num 1, Value.num 0, Value.num 0, Value.num 1, Value.num 20]

Theseus.Library.Ring.window_iff (o : Outcome) : OutcomeOf Library.Ring.window o ↔ o = Outcome.normal 20

Theseus.Library.Ring.weighted_iff (o : Outcome) : OutcomeOf Library.Ring.weighted o ↔ o = Outcome.normal 50

Theseus.Library.Ring.Client.Scan.visit {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n j : Nat}
  {it : Library.Ring.IteratorResult} {k : Code} {vs : Stack} {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {xs ys : List Int} (api : Library.Ring.Iterators p V I L) (recover : Library.Ring.Recover V A)
  (method : isMethod p Library.Ring.unequalName = true) (f : String) (phase : Logic.Object.Ordinary k)
  (name : m.lookup "d21" = Except.ok (Value.loc it.site.loc))
  (ring : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (tracked : L.held it m) (valid : j ≤ xs.length) (remaining : List.drop j xs = ys)
  (room : m.blocks.size + (21 * ys.length + 10) ≤ 2 ^ 31)
  (next :
    ∀ (final : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m final (21 * ys.length + 10) fun x => True) →
        Logic.Indexed.heap γ final ∗
            V.own (Library.Ring.Client.fresh n).site n γ xs ∗
              I.own it.site γ (Library.Ring.Client.fresh n).site.loc xs.length ∗ R ⊢
          Logic.wp p (State.live k vs final) h Φ) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh n).site n γ xs ∗ I.own it.site γ (Library.Ring.Client.fresh n).site.loc j ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.Scan.testCode f k) vs m) hist Φ

Theseus.Library.Ring.Client.Scan.execute {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n : Nat} {k : Code} {vs : Stack}
  {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {xs : List Int}
  (api : Library.Ring.Iterators p V I L) (recover : Library.Ring.Recover V A)
  (method : isMethod p Library.Ring.unequalName = true) (f : String) (phase : Logic.Object.Ordinary k)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (ring : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (room : m.blocks.size + (7 + (21 * xs.length + 10)) ≤ 2 ^ 31)
  (next :
    ∀ (final : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m final (7 + (21 * xs.length + 10)) fun x => True) →
        Logic.Indexed.heap γ final ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
          Logic.wp p (State.live k vs final) h Φ) :
  Logic.Indexed.heap γ m ∗ V.own (Library.Ring.Client.fresh n).site n γ xs ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Ring.Client.Scan.scan f) :: k) vs m) hist Φ

Theseus.Library.Ring.Client.Weighted.openBody {p : Program} {m : Memory} {k : Code} (f : String) :
  Logic.To p (State.live (Instr.exec (Library.Ring.Client.Weighted.body f) :: k) [] m)
    (State.live (Instr.eval (Library.Ring.Client.Weighted.term f) :: Library.Ring.Client.Weighted.pending f k) []
      m.enter)

Theseus.Library.Ring.Client.Weighted.storeTerm {p : Program} {m : Memory} {a b : Nat} {x w z : Int} {γ : Iris.GName}
  {k : Code} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {mid : Memory} (f : String)
  (step : Logic.Indexed.Changes m.enter mid 10 fun x => False)
  (weight : m.lookup "d19" = Except.ok (Value.loc { block := a }))
  (result : m.lookup "d20" = Except.ok (Value.loc { block := b })) (rt : m.constantFloor = none)
  (sum : Logic.Fits (z + w * x)) (more : Logic.Fits (w + 1))
  (next :
    ∀ (out : Memory),
      (Logic.Indexed.Changes m out 10 fun x => True) →
        Logic.Indexed.heap γ out ∗ Library.Ring.Client.Weighted.registers γ a b (w + 1) (z + w * x) ∗ R ⊢
          Logic.wp p (State.live k [] out) hist Φ) :
  Logic.Indexed.heap γ mid ∗ Library.Ring.Client.Weighted.registers γ a b w z ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.Weighted.pending f k) [Value.num (w * x)] mid) hist Φ

Theseus.Library.Ring.Client.Weighted.accumulateTerm {p : Program} {V : Library.Ring.View}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {it : Library.Ring.IteratorResult}
  {s : Library.Ring.Site} {n j a b : Nat} {xs : List Int} {x w z : Int} {γ : Iris.GName} {k : Code} {hist : Logic.Word}
  {Φ : Logic.Post} {R : Logic.Assertion} (api : Library.Ring.IteratorOps p V I) (f : String) (live : V.live s n m)
  (held : L.held it m) (name : m.lookup "d21" = Except.ok (Value.loc it.site.loc)) (valid : xs[j]? = some x)
  (weight : m.lookup "d19" = Except.ok (Value.loc { block := a }))
  (result : m.lookup "d20" = Except.ok (Value.loc { block := b })) (fit : Logic.Fits (w * x))
  (sum : Logic.Fits (z + w * x)) (more : Logic.Fits (w + 1)) (phase : Logic.Object.Ordinary k)
  (room : m.blocks.size + 10 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      (Logic.Indexed.Changes m out 10 fun x => True) →
        Logic.Indexed.heap γ out ∗
            V.own s n γ xs ∗
              I.own it.site γ s.loc j ∗ Library.Ring.Client.Weighted.registers γ a b (w + 1) (z + w * x) ∗ R ⊢
          Logic.wp p (State.live k [] out) (hist ++ Library.Ring.derefEvents m.enter) Φ) :
  Logic.Indexed.heap γ m ∗
      V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ Library.Ring.Client.Weighted.registers γ a b w z ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Ring.Client.Weighted.body f) :: k) [] m) hist Φ

Theseus.Library.Ring.Client.Weighted.Filling.after {m out : Memory} {n j d : Nat} {W : Nat → Prop}
  (h : Library.Ring.Client.Weighted.Filling n j m) (step : Logic.Indexed.Changes m out d W) :
  Library.Ring.Client.Weighted.Filling n j out

Theseus.Library.Ring.Client.Weighted.Filling.name {m : Memory} {n j : Nat}
  (h : Library.Ring.Client.Weighted.Filling n j m) : m.lookup "d18" = Except.ok (Value.loc { block := j })

Theseus.Library.Ring.Client.Weighted.Filling.ring {m : Memory} {n j : Nat}
  (h : Library.Ring.Client.Weighted.Filling n j m) :
  m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc)

Theseus.Library.Ring.Client.Weighted.Filling.outside {m : Memory} {n j : Nat}
  (h : Library.Ring.Client.Weighted.Filling n j m) : (Library.Ring.Client.fresh n).site.outside { block := j }

Theseus.Library.Ring.Client.Weighted.scopesRestored {m out : Memory} {d : Nat} {W : Nat → Prop}
  (step : Logic.Indexed.Changes m.enter out d W) :
  Logic.Indexed.Changes m (Library.Ring.Client.Weighted.restoreScope m out) d W

Theseus.Library.Ring.Client.Weighted.closeBody {p : Program} {m out : Memory} {d : Nat} {W : Nat → Prop} {k : Code}
  {vs : Stack} (step : Logic.Indexed.Changes m.enter out d W) :
  Logic.To p (State.live (Instr.leave :: k) vs out) (State.live k vs (Library.Ring.Client.Weighted.restoreScope m out))

Theseus.Library.Ring.Client.Weighted.Filling.leave {p : Program} {m : Memory} {n j : Nat} {k : Code} {vs : Stack}
  (h : Library.Ring.Client.Weighted.Filling n j m) :
  Logic.To p (State.live (Instr.leave :: k) vs m) (State.live k vs (Library.Ring.Client.Weighted.finished n j m))

Theseus.Library.Ring.Client.Weighted.Filling.close {m : Memory} {n j : Nat}
  (h : Library.Ring.Client.Weighted.Filling n j m) :
  Library.Ring.Client.Context n (Library.Ring.Client.Weighted.finished n j m)

Theseus.Library.Ring.Client.Weighted.Filling.keep {V : Library.Ring.View} {A : Library.Ring.Attachment} {m : Memory}
  {n j : Nat} (h : Library.Ring.Client.Weighted.Filling n j m) (recover : Library.Ring.Recover V A)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m) :
  A.held (Library.Ring.Client.fresh n) (Library.Ring.Client.Weighted.finished n j m) ∧
    V.live (Library.Ring.Client.fresh n).site n (Library.Ring.Client.Weighted.finished n j m)

Theseus.Library.Ring.Client.Weighted.complete {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n j : Nat} {γ : Iris.GName} {x : Int} {xs : List Int} (api : Library.Ring.Operations p V)
  (recover : Library.Ring.Recover V A) (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Logic.Post)
  (h : Library.Ring.Client.Weighted.Filling n j m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (held : A.held (Library.Ring.Client.fresh n) m) (r : Nat) (pos : 1 ≤ x) (last : x + ↑r = 7)
  (room : m.blocks.size + 18 * r ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (ev : Logic.Word),
      Library.Ring.Client.Context n out →
        V.live (Library.Ring.Client.fresh n).site n out →
          A.held (Library.Ring.Client.fresh n) out →
            out.blocks.size ≤ m.blocks.size + 18 * r →
              Logic.Indexed.heap γ out ∗
                  Library.Ring.Client.rights V γ n (Library.Ring.Client.Weighted.insertMany n r xs x) ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest tail) [] out) ev Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.Weighted.carried V γ n j xs x ⊢
    Logic.wp p (State.live (Library.Ring.Client.Weighted.head f tail) [] m) hist Φ

Theseus.Library.Ring.Client.Weighted.fill {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n : Nat} {γ : Iris.GName} (api : Library.Ring.Operations p V) (recover : Library.Ring.Recover V A)
  (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Logic.Post) (ctx : Library.Ring.Client.Context n m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) (held : A.held (Library.Ring.Client.fresh n) m)
  (room : m.blocks.size + 109 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (ev : Logic.Word),
      Library.Ring.Client.Context n out →
        V.live (Library.Ring.Client.fresh n).site n out →
          A.held (Library.Ring.Client.fresh n) out →
            out.blocks.size ≤ m.blocks.size + 109 →
              Logic.Indexed.heap γ out ∗
                  Library.Ring.Client.rights V γ n (Library.Ring.Client.Weighted.insertMany n 6 [] 1) ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest tail) [] out) ev Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n [] ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Weighted.filling f :: tail)) [] m) hist Φ

Theseus.Library.Ring.Client.Weighted.Sum.fold {xs : List Int} {w z last answer : Int}
  (h : Library.Ring.Client.Weighted.Sum w z xs last answer) :
  List.foldl Library.Ring.Client.Weighted.update (w, z) xs = (last, answer)

Theseus.Library.Ring.Client.Weighted.sumWindow : Library.Ring.Client.Weighted.Sum 1 0 [3, 4, 5, 6] 5 50

Theseus.Library.Ring.Client.Weighted.namesAfter {m out : Memory} {n a b : Nat}
  (made : Library.Ring.Client.Weighted.installed m out)
  (ring : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (weight : m.lookup "d19" = Except.ok (Value.loc { block := a }))
  (result : m.lookup "d20" = Except.ok (Value.loc { block := b })) :
  Library.Ring.Client.Weighted.Names n a b (Library.Ring.Client.Weighted.cursor m) out

Theseus.Library.Ring.Client.Weighted.foldAll {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n a b : Nat} {k : Code}
  {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {xs : List Int} {w z last answer : Int}
  (api : Library.Ring.Iterators p V I L) (recover : Library.Ring.Recover V A)
  (method : isMethod p Library.Ring.unequalName = true) (f : String) (phase : Logic.Object.Ordinary k)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (ring : m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc))
  (weight : m.lookup "d19" = Except.ok (Value.loc { block := a }))
  (result : m.lookup "d20" = Except.ok (Value.loc { block := b }))
  (ok : Library.Ring.Client.Weighted.Sum w z xs last answer)
  (room : m.blocks.size + (7 + (21 * xs.length + 10)) ≤ 2 ^ 31)
  (next :
    ∀ (final : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m final (7 + (21 * xs.length + 10)) fun x => True) →
        Logic.Indexed.heap γ final ∗
            V.own (Library.Ring.Client.fresh n).site n γ xs ∗
              Library.Ring.Client.Weighted.registers γ a b last answer ∗ R ⊢
          Logic.wp p (State.live k [] final) h Φ) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh n).site n γ xs ∗ Library.Ring.Client.Weighted.registers γ a b w z ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Ring.Client.traversal f) :: k) [] m) hist Φ

Theseus.Library.Ring.Client.Weighted.enter {p : Program} {m : Memory} {n j : Nat} {x : Int} {b : Block}
  (h : Library.Ring.Client.Weighted.Filling n j m)
  (slot : Logic.Indexed.Slot m { block := j } b 0 Ty.int Phase.live (Value.num x)) (le : x ≤ 6) (f : String)
  (tail : List Stmt) :
  Logic.To p (State.live (Library.Ring.Client.Weighted.head f tail) [] m)
    (State.live
      (Instr.eval (Library.Ring.Client.Weighted.insertCall f) ::
        Instr.drop :: Instr.leave :: Library.Ring.Client.Weighted.again f tail)
      [] m.enter)

Theseus.Library.Ring.Client.Weighted.backEdge {p : Program} {m : Memory} {n j : Nat} {x : Int} {b : Block}
  (h : Library.Ring.Client.Weighted.Filling n j m)
  (slot : Logic.Indexed.Slot m { block := j } b 0 Ty.int Phase.live (Value.num x)) (fits : Logic.Fits (x + 1))
  (f : String) (tail : List Stmt) :
  Logic.To p (State.live (Library.Ring.Client.Weighted.again f tail) [] m)
    (State.live (Library.Ring.Client.Weighted.head f tail) []
      (Logic.Indexed.put m { block := j } b (Value.num (x + 1))))

Theseus.Library.Ring.Client.Weighted.iteration {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n j : Nat} {γ : Iris.GName} {x : Int} {xs : List Int} (api : Library.Ring.Operations p V)
  (recover : Library.Ring.Recover V A) (f : String) (tail : List Stmt) (hist : Logic.Word) (Φ : Logic.Post)
  (h : Library.Ring.Client.Weighted.Filling n j m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (held : A.held (Library.Ring.Client.fresh n) m) (le : x ≤ 6) (fits : Logic.Fits (x + 1))
  (room : m.blocks.size + Library.Ring.pushCost n xs ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory) (ev : Logic.Word),
      Library.Ring.Client.Weighted.Filling n j out →
        V.live (Library.Ring.Client.fresh n).site n out →
          A.held (Library.Ring.Client.fresh n) out →
            out.blocks.size = m.blocks.size + Library.Ring.pushCost n xs →
              Logic.Indexed.heap γ out ∗
                  Library.Ring.Client.Weighted.carried V γ n j (Library.Ring.Model.window n xs x) (x + 1) ⊢
                Logic.wp p (State.live (Library.Ring.Client.Weighted.head f tail) [] out) ev Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.Weighted.carried V γ n j xs x ⊢
    Logic.wp p (State.live (Library.Ring.Client.Weighted.head f tail) [] m) hist Φ

Theseus.Library.Ring.Client.Weighted.outside {m : Memory} (i : Nat) (lt : i < m.blocks.size) :
  ¬(Library.Ring.Client.Weighted.cursor m).owns i

Theseus.Library.Ring.Client.Weighted.closed {m mid out final : Memory} {cost : Nat} {W : Nat → Prop}
  (made : Library.Ring.Client.Weighted.installed m mid) (step : Logic.Indexed.Changes mid out cost W)
  (gone : (Library.Ring.Client.Weighted.cursor m).Destroyed out final) :
  Logic.Indexed.Changes m (Library.Ring.Client.Weighted.restoreScope m final) (7 + cost) fun x => True

Theseus.Library.Ring.Client.Weighted.expire {m mid out final : Memory} {cost : Nat} {W : Nat → Prop}
  (made : Library.Ring.Client.Weighted.installed m mid) (step : Logic.Indexed.Changes mid out cost W)
  (gone : (Library.Ring.Client.Weighted.cursor m).Destroyed out final) :
  final.leave = Library.Ring.Client.Weighted.restoreScope m final

Theseus.Library.Ring.Client.Weighted.exit {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView}
  {L : Library.Ring.IteratorLifetime I} {m mid out : Memory} {cost : Nat} {W : Nat → Prop} {γ : Iris.GName} {k : Code}
  {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion} {parent : Addr} {j : Nat} {vs : Stack}
  (api : Library.Ring.Iterators p V I L) (rt : m.constantFloor = none)
  (made : Library.Ring.Client.Weighted.installed m mid) (tracked : L.held (Library.Ring.Client.Weighted.cursor m) mid)
  (step : Logic.Indexed.Changes mid out cost W)
  (next :
    ∀ (after : Memory),
      (Logic.Indexed.Changes m after (7 + cost) fun x => True) →
        Logic.Indexed.heap γ after ∗ R ⊢ Logic.wp p (State.live k vs after) hist Φ) :
  Logic.Indexed.heap γ out ∗
      (I.own (Library.Ring.Client.Weighted.cursor m).site γ parent j ∗
          (Library.Ring.Client.Weighted.cursor m).storage γ) ∗
        R ⊢
    Logic.wp p (State.live (Instr.leave :: k) vs out) hist Φ

Theseus.Library.Ring.Client.Weighted.addFinish {p : Program} {m : Memory} {b : Block} {a : Nat} {y z : Int} {k : Code}
  {vs : Stack} (dest : String) (name : m.lookup "d20" = Except.ok (Value.loc { block := a }))
  (slot : Logic.Indexed.Slot m { block := a } b 0 Ty.int Phase.live (Value.num z)) (fits : Logic.Fits (z + y)) :
  Logic.To p (State.live (Library.Ring.Client.Weighted.addCode dest k) (Value.num y :: vs) m)
    (State.live k vs (Logic.Indexed.put m { block := a } b (Value.num (z + y))))

Theseus.Library.Ring.Client.Weighted.product {p : Program} {V : Library.Ring.View} {I : Library.Ring.IteratorView}
  {m : Memory} {b : Block} {it : Library.Ring.IteratorResult} {s : Library.Ring.Site} {n j a : Nat} {xs : List Int}
  {x w : Int} {γ : Iris.GName} {k : Code} {vs : Stack} {hist : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  (api : Library.Ring.IteratorOps p V I) (live : V.live s n m) (active : I.live it.site m)
  (name : m.lookup "d21" = Except.ok (Value.loc it.site.loc)) (valid : xs[j]? = some x)
  (weight : m.lookup "d19" = Except.ok (Value.loc { block := a }))
  (slot : Logic.Indexed.Slot m { block := a } b 0 Ty.int Phase.live (Value.num w)) (fit : Logic.Fits (w * x))
  (phase : Logic.Object.Ordinary k) (room : m.blocks.size + 10 ≤ 2 ^ 31) (pos op atVar : String)
  (next :
    ∀ (out : Memory),
      (Logic.Indexed.Changes m out 10 fun x => False) →
        Logic.Indexed.heap γ out ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
          Logic.wp p (State.live k (Value.num (w * x) :: vs) out) (hist ++ Library.Ring.derefEvents m) Φ) :
  Logic.Indexed.heap γ m ∗ V.own s n γ xs ∗ I.own it.site γ s.loc j ∗ R ⊢
    Logic.wp p (State.live (Instr.eval (Library.Ring.Client.Weighted.multiply pos op atVar) :: k) vs m) hist Φ

Theseus.Library.Ring.Client.Weighted.finish {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n a b : Nat} {γ : Iris.GName} {f : String} {xs : List Int} {w z : Int} (api : Library.Ring.Spec p V A)
  (recover : Library.Ring.Recover V A) (locals : Library.Ring.Client.Weighted.Locals n a b m)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh n).site n γ xs ∗
        Library.Ring.Client.Weighted.registers γ a b w z ∗ Library.Ring.Client.Weighted.storage γ n a b ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest [Library.Ring.Client.Weighted.finalRead f]) [] m) hist
      (Library.Ring.Client.post z)

Theseus.Library.Ring.Client.Weighted.calculate {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {γ : Iris.GName} {f : String}
  (api : Library.Ring.API p V A I L) (recover : Library.Ring.Recover V A)
  (method : isMethod p Library.Ring.unequalName = true) (ctx : Library.Ring.Client.Context 4 m)
  (held : A.held (Library.Ring.Client.fresh 4) m) (live : V.live (Library.Ring.Client.fresh 4).site 4 m)
  (room : m.blocks.size + 103 ≤ 2 ^ 31) (hist : Logic.Word) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ 4 [3, 4, 5, 6] ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Weighted.setup f)) [] m) hist
      (Library.Ring.Client.post 50)

Theseus.Library.Ring.Client.verifyWeighted {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {f : String} (api : Library.Ring.API p V A I L)
  (recover : Library.Ring.Recover V A) (method : isMethod p Library.Ring.unequalName = true)
  (entry : Library.Ring.Client.Entry p f 4 (Library.Ring.Client.Weighted.tail f)) :
  Logic.VerifiedMain p (fun x => x = 50) fun x => False

Theseus.Library.Ring.Client.Weighted.Locals.after {m out : Memory} {n a b cost : Nat} {W : Nat → Prop}
  (l : Library.Ring.Client.Weighted.Locals n a b m) (step : Logic.Indexed.Changes m out cost W) :
  Library.Ring.Client.Weighted.Locals n a b out

Theseus.Library.Ring.Client.Weighted.Locals.ring {m : Memory} {n a b : Nat}
  (l : Library.Ring.Client.Weighted.Locals n a b m) :
  m.lookup "d17" = Except.ok (Value.loc (Library.Ring.Client.fresh n).site.loc)

Theseus.Library.Ring.Client.Weighted.Locals.weightName {m : Memory} {n a b : Nat}
  (l : Library.Ring.Client.Weighted.Locals n a b m) : m.lookup "d19" = Except.ok (Value.loc { block := a })

Theseus.Library.Ring.Client.Weighted.Locals.resultName {m : Memory} {n a b : Nat}
  (l : Library.Ring.Client.Weighted.Locals n a b m) : m.lookup "d20" = Except.ok (Value.loc { block := b })

Theseus.Library.Ring.Client.Weighted.declare {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {m : Memory} {n : Nat} {γ : Iris.GName} {xs : List Int} {hist : Logic.Word} {Φ : Logic.Post} (f : String)
  (ctx : Library.Ring.Client.Context n m) (held : A.held (Library.Ring.Client.fresh n) m)
  (live : V.live (Library.Ring.Client.fresh n).site n m) (room : m.blocks.size + 2 ≤ 2 ^ 31)
  (next :
    ∀ (a b : Nat) (out : Memory),
      Library.Ring.Client.Weighted.Locals n a b out →
        A.held (Library.Ring.Client.fresh n) out →
          V.live (Library.Ring.Client.fresh n).site n out →
            out.blocks.size = m.blocks.size + 2 →
              Logic.Indexed.heap γ out ∗
                  V.own (Library.Ring.Client.fresh n).site n γ xs ∗
                    Library.Ring.Client.Weighted.registers γ a b 1 0 ∗ Library.Ring.Client.Weighted.storage γ n a b ⊢
                Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Weighted.compute f)) [] out) hist
                  Φ) :
  Logic.Indexed.heap γ m ∗ Library.Ring.Client.rights V γ n xs ⊢
    Logic.wp p (State.live (Library.Ring.Client.rest (Library.Ring.Client.Weighted.setup f)) [] m) hist Φ

Theseus.Library.Ring.Client.entryWeightedBody :
  Library.Ring.Client.Entry Library.Ring.weighted Library.Ring.Client.weightedFile 4
    (Library.Ring.Client.Weighted.tail Library.Ring.Client.weightedFile)

Theseus.Library.Ring.Client.Weighted.inserted : Library.Ring.Client.Weighted.insertMany 4 6 [] 1 = [3, 4, 5, 6]

Theseus.Library.Ring.Client.Weighted.inc {p : Program} {m : Memory} {i : Nat} {b : Block} {x : Int} {id : String}
  (op arg : String) (name : m.lookup id = Except.ok (Value.loc { block := i }))
  (slot : Logic.Indexed.Slot m { block := i } b 0 Ty.int Phase.live (Value.num x)) (fits : Logic.Fits (x + 1)) :
  Logic.Exec p (Library.Ring.Client.Weighted.increment op arg id) m
    (Logic.Indexed.put m { block := i } b (Value.num (x + 1)))

Theseus.Library.Ring.Client.Weighted.test {p : Program} {m : Memory} {i : Nat} {b : Block} {x : Int} (f : String)
  (name : m.lookup "d18" = Except.ok (Value.loc { block := i }))
  (slot : Logic.Indexed.Slot m { block := i } b 0 Ty.int Phase.live (Value.num x)) :
  Logic.Eval p (Library.Ring.Client.Weighted.guardExpr f) m (Value.num (if x ≤ 6 then 1 else 0)) m

Theseus.Library.Ring.Client.Weighted.Names.after {m out : Memory} {n a b cost : Nat} {it : Library.Ring.IteratorResult}
  {W : Nat → Prop} (h : Library.Ring.Client.Weighted.Names n a b it m) (step : Logic.Indexed.Changes m out cost W) :
  Library.Ring.Client.Weighted.Names n a b it out

Theseus.Library.Ring.Client.Weighted.visitAll {p : Program} {V : Library.Ring.View} {A : Library.Ring.Attachment}
  {I : Library.Ring.IteratorView} {L : Library.Ring.IteratorLifetime I} {m : Memory} {n a b j : Nat}
  {it : Library.Ring.IteratorResult} {k : Code} {γ : Iris.GName} {hist : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {xs ys : List Int} {w z last answer : Int} (api : Library.Ring.Iterators p V I L)
  (recover : Library.Ring.Recover V A) (method : isMethod p Library.Ring.unequalName = true) (f : String)
  (phase : Logic.Object.Ordinary k) (names : Library.Ring.Client.Weighted.Names n a b it m)
  (held : A.held (Library.Ring.Client.fresh n) m) (live : V.live (Library.Ring.Client.fresh n).site n m)
  (tracked : L.held it m) (valid : j ≤ xs.length) (remaining : List.drop j xs = ys)
  (ok : Library.Ring.Client.Weighted.Sum w z ys last answer) (room : m.blocks.size + (21 * ys.length + 10) ≤ 2 ^ 31)
  (next :
    ∀ (final : Memory) (h : Logic.Word),
      (Logic.Indexed.Changes m final (21 * ys.length + 10) fun x => True) →
        Logic.Indexed.heap γ final ∗
            V.own (Library.Ring.Client.fresh n).site n γ xs ∗
              I.own it.site γ (Library.Ring.Client.fresh n).site.loc xs.length ∗
                Library.Ring.Client.Weighted.registers γ a b last answer ∗ R ⊢
          Logic.wp p (State.live k [] final) h Φ) :
  Logic.Indexed.heap γ m ∗
      V.own (Library.Ring.Client.fresh n).site n γ xs ∗
        I.own it.site γ (Library.Ring.Client.fresh n).site.loc j ∗
          Library.Ring.Client.Weighted.registers γ a b w z ∗ R ⊢
    Logic.wp p (State.live (Library.Ring.Client.Weighted.checkNext f k) [] m) hist Φ

Theseus.Library.Ring.weightedComparison : isMethod Library.Ring.weighted Library.Ring.unequalName = true

Theseus.Library.Ring.verifiedWeighted : Logic.VerifiedMain Library.Ring.weighted (fun x => x = 50) fun x => False

Theseus.Library.Ring.safeWeighted : Logic.NormalResult Library.Ring.weighted 50

Theseus.Library.Ring.onlyWeighted {o : Outcome} (path : OutcomeOf Library.Ring.weighted o) : o = Outcome.normal 50
```

## Call evaluation order

```lean
Theseus.Logic.Segment.call3 {p : Program} {i : Info} {fn : String} {m : Memory} {k : Code} {vs : Stack} {stop : State}
  {word : List RollbackTrace.Event} {a b c : Expr} {x y z : Value}
  (run : Logic.Segment p (State.live (Instr.invoke i fn [0, 1, 2] :: k) (z :: y :: x :: vs) m) stop word)
  (step : State.live (Instr.invoke i fn [0, 1, 2] :: k) (z :: y :: x :: vs) m ≠ stop) (first : Logic.Eval p a m x m)
  (second : Logic.Eval p b m y m) (third : Logic.Eval p c m z m) :
  Logic.Segment p (State.live (Instr.eval (Expr.call i fn [a, b, c]) :: k) vs m) stop word

Theseus.Logic.Arguments.member {p : Program} {m : Memory} {i : Info} {k : Code} {vs : Stack} {fn : String}
  {self arg : Expr} (method : isMethod p fn = true) :
  Logic.To p (State.live (Instr.eval (Expr.call i fn [self, arg]) :: k) vs m)
    (State.live (Instr.eval self :: Instr.eval arg :: Instr.invoke i fn [0, 1] :: k) vs m)
```

## Reverse input and loop invariant

```lean
Theseus.Library.Reverse.matches_program : Library.Reverse.source.Matches Library.Reverse.program

Theseus.Library.Reverse.source_valid : Library.Reverse.source.Valid

Theseus.Library.Reverse.Invariant.start {α : Type} (xs : List α) : Library.Reverse.Invariant xs xs 0 xs.length

Theseus.Library.Reverse.Invariant.bounds {α : Type} {xs ys : List α} {i n : Nat}
  (h : Library.Reverse.Invariant xs ys i n) :
  ys.length = xs.length ∧ i ≤ n ∧ i + n = xs.length ∧ i + Library.Reverse.variant i n = xs.length / 2

Theseus.Library.Reverse.Invariant.step {α : Type} {xs ys : List α} {i n : Nat} (h : Library.Reverse.Invariant xs ys i n)
  (active : 0 < Library.Reverse.variant i n) :
  i < n - 1 ∧
    n - 1 < ys.length ∧
      Library.Reverse.variant (i + 1) (n - 1) + 1 = Library.Reverse.variant i n ∧
        ∃ x y,
          ys[i]? = some x ∧
            ys[n - 1]? = some y ∧ Library.Reverse.Invariant xs ((ys.set i y).set (n - 1) x) (i + 1) (n - 1)

Theseus.Library.Reverse.Invariant.exit {α : Type} {xs ys : List α} {i n : Nat} (h : Library.Reverse.Invariant xs ys i n)
  (done : Library.Reverse.variant i n = 0) : ys = xs.reverse

Theseus.Library.Reverse.Invariant.test_arithmetic {α : Type} {xs ys : List α} {i n : Nat}
  (h : Library.Reverse.Invariant xs ys i n) (limit : xs.length ≤ 2147483647) :
  integerOp Ty.int "-" (↑n) 1 = Except.ok (Value.num (↑n - 1)) ∧
    integerOp Ty.int "<" (↑i) (↑n - 1) = Except.ok (boolean (decide (0 < Library.Reverse.variant i n)))

Theseus.Library.Reverse.Invariant.step_arithmetic {α : Type} {xs ys : List α} {i n : Nat}
  (h : Library.Reverse.Invariant xs ys i n) (limit : xs.length ≤ 2147483647)
  (active : 0 < Library.Reverse.variant i n) :
  integerOp Ty.int "-" (↑n) 1 = Except.ok (Value.num ↑(n - 1)) ∧
    integerOp Ty.int "+" (↑i) 1 = Except.ok (Value.num ↑(i + 1))

Theseus.Library.Reverse.At.test {s : Library.Reverse.Source} {p : Program} {m : Memory} {v : Library.Reverse.Vars}
  {i n : Nat} {bi bn : Block} {xs ys : List Int} (h : Library.Reverse.At s m v i n bi bn)
  (inv : Library.Reverse.Invariant xs ys i n) (limit : xs.length ≤ 2147483647) :
  Logic.Eval p s.test m (boolean (decide (0 < Library.Reverse.variant i n))) m

Theseus.Library.Reverse.At.after {s : Library.Reverse.Source} {m : Memory} {v : Library.Reverse.Vars} {i n : Nat}
  {bi bn : Block} (h : Library.Reverse.At s m v i n bi bn) (b : Block) (x y : Int) :
  Library.Reverse.At s (Library.Reverse.after m v i n bi bn b x y) v (i + 1) (n - 1)
    (Library.Reverse.written bi v.i ↑(i + 1)) (Library.Reverse.written bn v.n ↑(n - 1))

Theseus.Library.Reverse.exec_init {p : Program} {m : Memory} (s : Library.Reverse.Source)
  (room : m.blocks.size < 2 ^ 31) (nz : m.blocks.size ≠ 0) :
  Logic.Exec p s.init m.enter (Library.Reverse.localMem m s.iId (Library.Reverse.initialized s.iId 0))

Theseus.Library.Reverse.exec_body {s : Library.Reverse.Source} {p : Program} {m : Memory} {v : Library.Reverse.Vars}
  {i n g : Nat} {bi bn b : Block} {xs ys : List Int} {x y : Int} (h : Library.Reverse.At s m v i n bi bn)
  (room : m.blocks.size < 2 ^ 31) (inv : Library.Reverse.Invariant xs ys i n) (limit : xs.length ≤ 2147483647)
  (active : 0 < Library.Reverse.variant i n) (lhs : Logic.Indexed.Slot m (v.loc i) b g Ty.int Phase.live (Value.num x))
  (rhs : Logic.Indexed.Slot m (v.loc (n - 1)) b g Ty.int Phase.live (Value.num y)) (scalar : b.elements = none) :
  Logic.Exec p s.body m (Library.Reverse.after m v i n bi bn b x y)

Theseus.Library.Reverse.after_base {s : Library.Reverse.Source} {m : Memory} {v : Library.Reverse.Vars} {i n : Nat}
  {bi bn b : Block} {x y : Int} (old : m.blocks[v.base.block]? = some (some b))
  (h : Library.Reverse.At s m v i n bi bn) :
  (Library.Reverse.after m v i n bi bn b x y).blocks[v.base.block]? = some (some (Library.Reverse.swapped v i n b x y))

Theseus.Library.Reverse.after_size {m : Memory} {v : Library.Reverse.Vars} {i n : Nat} {bi bn b : Block} {x y : Int} :
  (Library.Reverse.after m v i n bi bn b x y).blocks.size = m.blocks.size + 1

Theseus.Library.Reverse.atLoop_at {s : Library.Reverse.Source} {m : Memory} {a : Addr} {len : Nat}
  (r : Logic.Indexed.Range m a len) (ok : s.Valid) :
  Library.Reverse.At s (Library.Reverse.atLoop s m a len) (Library.Reverse.vars m a) 0 len
    (Library.Reverse.initialized s.iId 0) (Library.Reverse.param Ty.int (Value.num ↑len))

Theseus.Library.Reverse.atLoop_frame {s : Library.Reverse.Source} {m : Memory} {a : Addr} {len : Nat}
  (r : Logic.Indexed.Range m a len) : Library.Reverse.Frame s m (Library.Reverse.atLoop s m a len) a 0

Theseus.Library.Reverse.invoke_to_loop {s : Library.Reverse.Source} {p : Program} {m : Memory} {a : Addr} {len : Nat}
  {k : Code} {vs : Stack} {info : Info} {order : List Nat} {args : Stack} (defn : s.Matches p) (ok : s.Valid)
  (r : Logic.Indexed.Range m a len) (room : m.blocks.size + Library.Reverse.cost len ≤ 2 ^ 31)
  (hd : gather order args = ([Value.ptr a, Value.num ↑len], vs)) :
  Logic.To p (State.live (Instr.invoke info s.fn order :: k) args m)
    (State.live (Instr.exec s.loop :: Instr.leave :: Instr.endCall s.fn Ty.void :: k) vs
      (Library.Reverse.atLoop s m a len))

Theseus.Library.Reverse.Frame.range {s : Library.Reverse.Source} {m cur : Memory} {a : Addr} {i len : Nat}
  (f : Library.Reverse.Frame s m cur a i) (r : Logic.Indexed.Range m a len) : Logic.Indexed.Range cur a len

Theseus.Library.Reverse.Frame.step {s : Library.Reverse.Source} {m cur : Memory} {a : Addr} {i n : Nat}
  {bi bn b : Block} (f : Library.Reverse.Frame s m cur a i)
  (h : Library.Reverse.At s cur (Library.Reverse.vars m a) i n bi bn) (old : cur.blocks[a.block]? = some (some b))
  (x y : Int) :
  Library.Reverse.Frame s m (Library.Reverse.after cur (Library.Reverse.vars m a) i n bi bn b x y) a (i + 1)

Theseus.Library.Reverse.Frame.exit {s : Library.Reverse.Source} {p : Program} {m cur : Memory} {a : Addr} {len : Nat}
  {k : Code} {vs : Stack} (f : Library.Reverse.Frame s m cur a (len / 2)) (ok : s.Valid) :
  Logic.To p (State.live (Instr.leave :: Instr.endCall s.fn Ty.void :: k) vs cur)
      (State.live k (Value.unit :: vs) cur.leave.leave) ∧
    Library.Reverse.Restored m cur.leave.leave a len ∧
      ∀ (j : Nat), j < m.blocks.size → cur.leave.leave.blocks[j]? = cur.blocks[j]?

Theseus.Library.Reverse.implementation {s : Library.Reverse.Source} {p : Program} (defn : s.Matches p) (ok : s.Valid) :
  Library.Reverse.Spec p s.fn
```

## Reversal clients and results

```lean
Theseus.Library.Reverse.Client.invoke {p : Program} {m : Memory} {id fn : String} {j n g row : Nat}
  {l : Library.Reverse.Client.Position} {γ : Iris.GName} {k : Code} {vs : Stack} {post : Logic.Post}
  {R : Logic.Assertion} {left xs right : List Int} (spec : Library.Reverse.Spec p fn)
  (view : Library.Reverse.Client.Buffer m id j n) (size : (left ++ xs ++ right).length = n) (fits : n ≤ 2147483647)
  (room : m.blocks.size + Library.Reverse.cost xs.length ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      Library.Reverse.Restored m out { block := j, index := left.length } xs.length →
        Logic.Indexed.heap γ out ∗ Logic.Indexed.slice γ { block := j } g (left ++ xs.reverse ++ right) ∗ R ⊢
          Logic.wp p (State.live k vs out) [] post) :
  Logic.Indexed.heap γ m ∗ Logic.Indexed.slice γ { block := j } g (left ++ xs ++ right) ∗ R ⊢
    Logic.wp p (State.live (Instr.exec (Library.Reverse.Client.call id fn l row n left.length xs.length) :: k) vs m) []
      post

Theseus.Library.Reverse.Client.start {p : Program} {id : String} {xs : List Int} {ss : List Stmt} {answer : Int}
  {loc : String} {pos : Nat → String}
  (entry :
    initial p =
      State.live
        [Instr.exec (Stmt.block (Logic.Indexed.Automatic.Site.statement id loc pos xs :: ss)),
          Instr.endCall "main" Ty.int]
        [] { })
  (size : xs.length < 2 ^ 32) (positive : 0 < xs.length) (fits : ∀ (z : Int), z ∈ xs → Logic.Fits z)
  (next :
    ∀ (γ : Iris.GName),
      Logic.Indexed.heap γ ((Library.Reverse.Client.site id).after xs) ∗
          Logic.Indexed.owner γ (Library.Reverse.Client.home id) Storage.auto Ty.int xs.length ∗
            Logic.Indexed.slice γ { block := Library.Reverse.Client.home id } 0 xs ⊢
        Logic.wp p (State.live (Library.Reverse.Client.code ss) [] ((Library.Reverse.Client.site id).after xs)) []
          (Library.Reverse.Client.result answer)) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Reverse.Client.cleanup {m : Memory} {γ : Iris.GName} {objects : Library.Reverse.Client.Objects}
  (h : Library.Reverse.Client.Footprint m (List.map Prod.fst objects)) :
  Logic.Indexed.heap γ m ∗ Library.Reverse.Client.issued γ objects ⊢
    |==> (Logic.Indexed.heap γ m.leave ∗ ⌜Library.Reverse.Client.Empty m.leave ∧ m.leave.scopes = [{ }]⌝)

Theseus.Library.Reverse.Client.finish {m : Memory} {γ : Iris.GName} {p : Program} {answer : Int} {e : Expr}
  {objects : Library.Reverse.Client.Objects} (h : Library.Reverse.Client.Footprint m (List.map Prod.fst objects))
  (val : Logic.Eval p e m (Value.num answer) m) :
  Logic.Indexed.heap γ m ∗ Library.Reverse.Client.issued γ objects ⊢
    Logic.wp p (State.live (Library.Reverse.Client.code [Stmt.ret (some e)]) [] m) []
      (Library.Reverse.Client.result answer)

Theseus.Library.Reverse.Client.Script.verify {p : Program} {d : Library.Reverse.Client.Layout} {fn : String}
  {xs : List Int} {answer : Int} {actions : List Library.Reverse.Client.Action}
  (entry : Library.Reverse.Client.Entry p d fn xs answer actions) (distinct : d.id ≠ d.frame) (positive : 0 < xs.length)
  (fit : xs.length ≤ 2147483647) (room : 3 + Library.Reverse.Client.expense actions ≤ 2 ^ 31)
  (values : ∀ (z : Int), z ∈ xs → Logic.Fits z) (bounded : Logic.Fits answer)
  (script : Library.Reverse.Client.Script p d fn xs answer actions) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Reverse.Client.Script.reverse {p : Program} {d : Library.Reverse.Client.Layout} {fn : String}
  {left xs right : List Int} {answer : Int} {line : Nat} {actions : List Library.Reverse.Client.Action}
  (spec : Library.Reverse.Spec p fn)
  (rest : Library.Reverse.Client.Script p d fn (left ++ xs.reverse ++ right) answer actions) :
  Library.Reverse.Client.Script p d fn (left ++ xs ++ right) answer
    (Library.Reverse.Client.Action.reverse line left.length xs.length :: actions)

Theseus.Library.Reverse.Client.Script.check {p : Program} {d : Library.Reverse.Client.Layout} {fn : String}
  {xs : List Int} {answer fail : Int} {line col : Nat} {actions : List Library.Reverse.Client.Action}
  {test : Library.Reverse.Client.Check} (ok : Library.Reverse.Client.Check.valid xs test)
  (rest : Library.Reverse.Client.Script p d fn xs answer actions) :
  Library.Reverse.Client.Script p d fn xs answer (Library.Reverse.Client.Action.check line col test fail :: actions)

Theseus.Library.Reverse.Client.Script.returnFrame {p : Program} {d : Library.Reverse.Client.Layout} {fn : String}
  {xs : List Int} {answer : Int} : Library.Reverse.Client.Script p d fn xs answer []

Theseus.Library.Reverse.Client.caller {p : Program} {fn : String} {l : Library.Reverse.Client.Position}
  (entry :
    Library.Reverse.Client.Entry p (Library.Reverse.Client.handwritten l) fn [7, 10, 20, 30, 9] 42
      Library.Reverse.Client.actions)
  (spec : Library.Reverse.Spec p fn) : Logic.VerifiedMain p (fun x => x = 42) fun x => False

Theseus.Library.Reverse.Client.generated {p : Program} {id fn : String} {l : Library.Reverse.Client.Position}
  {left xs right : List Int} {twice : Bool} {i : Nat} {answer : Int} (spec : Library.Reverse.Spec p fn)
  (entry :
    initial p =
      State.live
        [Instr.exec (Stmt.block (Library.Reverse.Client.generatedMain id fn l left xs right twice i)),
          Instr.endCall "main" Ty.int]
        [] { })
  (positive : 0 < (left ++ xs ++ right).length) (fit : (left ++ xs ++ right).length ≤ 2147483647)
  (room : 2 + 2 * Library.Reverse.cost xs.length ≤ 2 ^ 31)
  (values : ∀ (z : Int), z ∈ left ++ xs ++ right → Logic.Fits z)
  (atIndex : (Library.Reverse.Client.expected left xs right twice)[i]? = some answer) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Reverse.spec : Library.Reverse.Spec Library.Reverse.program Library.Reverse.source.fn

Theseus.Library.Reverse.verified : Logic.VerifiedMain Library.Reverse.program (fun x => x = 42) fun x => False

Theseus.Library.Reverse.safe (s : State)
  (path : Reaches Library.Reverse.program Policy.all (initial Library.Reverse.program) s) :
  match s, path with
  | State.live code values mem, path => ∃ t, Step Library.Reverse.program Policy.all s t
  | State.final (Outcome.normal n), path => n = 42
  | State.final (Outcome.terminated reason), path => False
  | State.final (Outcome.fault f), path => False

Theseus.Library.Reverse.only {o : Outcome} (path : OutcomeOf Library.Reverse.program o) : o = Outcome.normal 42

Theseus.Library.Reverse.witness : OutcomeOf Library.Reverse.program (Outcome.normal 42)

Theseus.Library.Reverse.exact_result (o : Outcome) : OutcomeOf Library.Reverse.program o ↔ o = Outcome.normal 42

Theseus.Library.Reverse.wrong_result {z : Int} (ne : z ≠ 42) :
  ¬Logic.VerifiedMain Library.Reverse.program (fun x => x = z) fun x => False
```

## Header linkage and FIFO model

```lean
Theseus.Header.Linked.function {h p : Program} {name : String} {fn : Func} (link : Header.Linked h p)
  (found : List.find? (fun x => x.name == name) h.funcs = some fn) :
  List.find? (fun x => x.name == name) p.funcs = some fn

Theseus.Header.Linked.record {h p : Program} {name : String} {cls : Record} (link : Header.Linked h p)
  (found : List.find? (fun x => x.name == name) h.records = some cls) :
  List.find? (fun x => x.name == name) p.records = some cls

Theseus.Header.Linked.constant {h p : Program} {name : String} {fn : Func} (link : Header.Linked h p)
  (found : List.find? (fun x => x.name == name) h.funcs = some fn) :
  h.constantFns.contains name = p.constantFns.contains name

Theseus.Library.Queue.linkA : Header.Linked Library.Queue.library Library.Queue.clientA

Theseus.Library.Queue.linkB : Header.Linked Library.Queue.library Library.Queue.clientB

Theseus.Library.history_refinement {σ Op Result τ : Type} (step : σ → Op → Result × σ) (spec : τ → Op → Result × τ)
  (R : σ → τ → Prop)
  (refineStep :
    ∀ {s : σ} {t : τ}, R s t → ∀ (op : Op), (step s op).fst = (spec t op).fst ∧ R (step s op).snd (spec t op).snd)
  {s : σ} {t : τ} (h : R s t) (ops : List Op) :
  (Library.history step s ops).fst = (Library.history spec t ops).fst ∧
    R (Library.history step s ops).snd (Library.history spec t ops).snd

Theseus.Library.Fifo.history_capacity {α : Type} {n : Nat} {xs : List α} (h : xs.length ≤ n)
  (ops : List (Library.Fifo.Request α)) : (Library.history (Library.Fifo.step n) xs ops).snd.length ≤ n

Theseus.Library.Circular.slot_bound {n : Nat} (positive : 0 < n) (head i : Nat) : Library.Circular.slot n head i < n

Theseus.Library.Circular.slot_zero {n head : Nat} (h : head < n) : Library.Circular.slot n head 0 = head

Theseus.Library.Circular.slot_advance (n head i : Nat) :
  Library.Circular.slot n (Library.Circular.slot n head 1) i = Library.Circular.slot n head (i + 1)

Theseus.Library.Circular.slot_wrap {n : Nat} (positive : 0 < n) : Library.Circular.slot n (n - 1) 1 = 0

Theseus.Library.Circular.slot_period {n head : Nat} (h : head < n) : Library.Circular.slot n head n = head

Theseus.Library.Circular.slot_injective {n head i j : Nat} (h : head < n) (hi : i < n) (hj : j < n)
  (same : Library.Circular.slot n head i = Library.Circular.slot n head j) : i = j

Theseus.Library.Circular.remainder {n a : Nat} (t : Ty) (positive : 0 < n)
  (fits : arithmetic t ↑(a / n) = Except.ok (Value.num ↑(a / n))) :
  integerOp t "%" ↑a ↑n = Except.ok (Value.num ↑(a % n))

Theseus.Library.Circular.remainder_int {n a : Nat} (positive : 0 < n) (bound : a ≤ 2147483647) :
  integerOp Ty.int "%" ↑a ↑n = Except.ok (Value.num ↑(a % n))

Theseus.Library.Circular.Represents.borrow {α : Type} {n : Nat} {cells : List α} (size : cells.length = n)
  (positive : 0 < n) : Library.Circular.Represents (Library.Circular.Buffer.borrow cells n) n []

Theseus.Library.Circular.Represents.pack {α : Type} (xs spare : List α) (positive : 0 < xs.length + spare.length) :
  Library.Circular.Represents
    { cells := xs ++ spare, capacity := xs.length + spare.length, head := 0, count := xs.length }
    (xs.length + spare.length) xs

Theseus.Library.Circular.Represents.front {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α} {x : α}
  (h : Library.Circular.Represents q n (x :: xs)) : q.cells[q.head]? = some x

Theseus.Library.Circular.Represents.advance {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α} {x : α}
  (h : Library.Circular.Represents q n (x :: xs)) : Library.Circular.Represents q.advance n xs

Theseus.Library.Circular.Represents.append {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (room : xs.length < n) (x : α) :
  Library.Circular.Represents (q.append x) n (xs ++ [x])

Theseus.Library.Circular.Represents.append_frame {α : Type} {n i : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (x : α) (other : i ≠ Library.Circular.slot n q.head xs.length) :
  (q.append x).cells[i]? = q.cells[i]?

Theseus.Library.Circular.Represents.full {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (eq : xs.length = n) (x : α) :
  q.step (Library.Fifo.Request.push x) = (Library.Fifo.Answer.pushed false, q)

Theseus.Library.Circular.Represents.empty {α : Type} {n : Nat} {q : Library.Circular.Buffer α}
  (h : Library.Circular.Represents q n []) (out : α) :
  q.step (Library.Fifo.Request.pop out) = (Library.Fifo.Answer.popped false out, q)

Theseus.Library.Circular.Represents.pop {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α} {x : α}
  (h : Library.Circular.Represents q n (x :: xs)) (out : α) :
  q.step (Library.Fifo.Request.pop out) = (Library.Fifo.Answer.popped true x, q.advance) ∧
    Library.Circular.Represents q.advance n xs

Theseus.Library.Circular.Represents.push {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (room : xs.length < n) (x : α) :
  q.step (Library.Fifo.Request.push x) = (Library.Fifo.Answer.pushed true, q.append x) ∧
    Library.Circular.Represents (q.append x) n (xs ++ [x])

Theseus.Library.Circular.Represents.size {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) : q.step Library.Fifo.Request.size = (Library.Fifo.Answer.size xs.length, q)

Theseus.Library.Circular.Represents.step {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (op : Library.Fifo.Request α) :
  (q.step op).fst = (Library.Fifo.step n xs op).fst ∧
    Library.Circular.Represents (q.step op).snd n (Library.Fifo.step n xs op).snd

Theseus.Library.Circular.Represents.trace {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (ops : List (Library.Fifo.Request α)) :
  (Library.history Library.Circular.Buffer.step q ops).fst = (Library.history (Library.Fifo.step n) xs ops).fst ∧
    Library.Circular.Represents (Library.history Library.Circular.Buffer.step q ops).snd n
      (Library.history (Library.Fifo.step n) xs ops).snd

Theseus.Library.Circular.Represents.push_arithmetic {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n) :
  integerOp Ty.int "+" ↑q.head ↑q.count = Except.ok (Value.num ↑(q.head + q.count)) ∧
    integerOp Ty.int "%" ↑(q.head + q.count) ↑q.capacity =
        Except.ok (Value.num ↑(Library.Circular.slot q.capacity q.head q.count)) ∧
      Library.Circular.slot q.capacity q.head q.count < q.cells.length ∧
        integerOp Ty.int "+" (↑q.count) 1 = Except.ok (Value.num ↑(q.count + 1))

Theseus.Library.Circular.Represents.pop_arithmetic {α : Type} {n : Nat} {q : Library.Circular.Buffer α} {xs : List α}
  (h : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
  q.head < q.cells.length ∧
    integerOp Ty.int "+" (↑q.head) 1 = Except.ok (Value.num ↑(q.head + 1)) ∧
      integerOp Ty.int "%" ↑(q.head + 1) ↑q.capacity =
          Except.ok (Value.num ↑(Library.Circular.slot q.capacity q.head 1)) ∧
        integerOp Ty.int "-" (↑q.count) 1 = Except.ok (Value.num ↑(q.count - 1))
```

## Abstract methods, FIFO frames and field access

```lean
Theseus.Logic.Indexed.Changes.refl (m : Memory) (W : Nat → Prop) : Logic.Indexed.Changes m m 0 W

Theseus.Logic.Indexed.Changes.trans {m mid out : Memory} {d e : Nat} {W : Nat → Prop}
  (h : Logic.Indexed.Changes m mid d W) (next : Logic.Indexed.Changes mid out e W) :
  Logic.Indexed.Changes m out (d + e) W

Theseus.Logic.Indexed.Changes.widen {m out : Memory} {d : Nat} {W V : Nat → Prop} (h : Logic.Indexed.Changes m out d W)
  (incl : ∀ (j : Nat), W j → V j) : Logic.Indexed.Changes m out d V

Theseus.Logic.Indexed.Changes.runtime {m out : Memory} {d : Nat} {W : Nat → Prop} (h : Logic.Indexed.Changes m out d W)
  (rt : m.constantFloor = none) : out.constantFloor = none

Theseus.Logic.Indexed.Changes.range {m out : Memory} {a : Addr} {n d : Nat} {W : Nat → Prop}
  (h : Logic.Indexed.Changes m out d W) (r : Logic.Indexed.Range m a n) : Logic.Indexed.Range out a n

Theseus.Logic.Indexed.Changes.write {m : Memory} {a : Addr} {b : Block} {W : Nat → Prop} {g : Nat} {ty : Ty} {v : Value}
  (h : Logic.Indexed.Slot m a b g ty Phase.live v) (w : Value) (allow : W a.block) :
  Logic.Indexed.Changes m (Logic.Indexed.put m a b w) 0 W

Theseus.Logic.Indexed.Changes.holes (m : Memory) (n : Nat) (W : Nat → Prop) :
  Logic.Indexed.Changes m { blocks := Logic.Object.holes m.blocks n, scopes := m.scopes } n W

Theseus.Logic.Indexed.Method.nullary {σ : Type} {c : Logic.Indexed.View σ} {p : Program} {name : String}
  {before after : σ} {value : Value} {cost : Nat} {writes : Nat → Prop} {P Q : Iris.GName → Logic.Assertion}
  {m : Memory} {i : Info} {k : Code} {vs : Stack} {γ : Iris.GName} {self : Expr}
  (spec : Logic.Indexed.Method p name c [] before after value cost writes P Q)
  (receiver : Logic.Eval p self m (Value.ptr c.loc) m) (ok : Logic.Object.Ordinary k) (live : c.live m)
  (room : m.blocks.size + cost ≤ 2 ^ 31) :
  Logic.Indexed.Apply γ p (Expr.call i name [self]) m k vs c before after value cost writes P Q

Theseus.Logic.Indexed.Method.unary {σ : Type} {c : Logic.Indexed.View σ} {p : Program} {name : String}
  {before after : σ} {value : Value} {cost : Nat} {writes : Nat → Prop} {P Q : Iris.GName → Logic.Assertion}
  {m : Memory} {i : Info} {k : Code} {vs : Stack} {γ : Iris.GName} {self arg : Expr} {v : Value}
  (spec : Logic.Indexed.Method p name c [v] before after value cost writes P Q)
  (receiver : Logic.Eval p self m (Value.ptr c.loc) m) (argument : Logic.Eval p arg m v m)
  (ok : Logic.Object.Ordinary k) (live : c.live m) (room : m.blocks.size + cost ≤ 2 ^ 31) :
  Logic.Indexed.Apply γ p (Expr.call i name [self, arg]) m k vs c before after value cost writes P Q

Theseus.Logic.Indexed.Apply.use {σ : Type} {c : Logic.Indexed.View σ} {p : Program} {before after : σ} {value : Value}
  {cost : Nat} {writes : Nat → Prop} {P Q : Iris.GName → Logic.Assertion} {m : Memory} {k : Code} {vs : Stack}
  {γ : Iris.GName} {R : Logic.Assertion} {w : Logic.Word} {Φ : Logic.Post} {call : Expr}
  (rule : Logic.Indexed.Apply γ p call m k vs c before after value cost writes P Q)
  (next :
    ∀ (out : Memory),
      c.live out →
        Logic.Indexed.Changes m out cost writes →
          Logic.Indexed.heap γ out ∗ c.own γ after ∗ Q γ ∗ R ⊢ Logic.wp p (State.live k (value :: vs) out) w Φ) :
  Logic.Indexed.heap γ m ∗ c.own γ before ∗ P γ ∗ R ⊢ Logic.wp p (State.live (Instr.eval call :: k) vs m) w Φ

Theseus.Logic.Indexed.View.receiver {σ : Type} {c : Logic.Indexed.View σ} {p : Program} {m : Memory} {self : Expr}
  {cls : String} {cat : Cat} {site : String} (live : c.live m) (obj : Logic.Eval p self m (Value.loc c.loc) m) :
  Logic.Eval p (Expr.unary { ty := (Ty.record cls).ptr, cat := cat, atLoc := site } "&" false self) m (Value.ptr c.loc)
    m

Theseus.Logic.Indexed.Automatic.Site.zeroFill {s : Logic.Indexed.Automatic.Site} {n : Nat} (nz : s.blocks.size ≠ 0) :
  (s.install (Logic.Indexed.Automatic.Site.building n 0 ∅)).fillScalarTail s.addr 0 (Value.num 0) =
    Except.ok (s.install (Logic.Indexed.Automatic.Site.active n ∅))

Theseus.Logic.Indexed.Automatic.Site.declareZeros {s : Logic.Indexed.Automatic.Site} {n : Nat} {loc : String}
  {p : Program} (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2 ^ 31) (size : n < 2 ^ 32) (positive : 0 < n) :
  Logic.Exec p (Logic.Indexed.Automatic.Site.zeros s.id loc n) s.before
    (s.install (Logic.Indexed.Automatic.Site.active n ∅))

Theseus.Logic.Indexed.Automatic.Site.declareInt {s : Logic.Indexed.Automatic.Site} {loc : String} {z : Int}
  {p : Program} (nz : s.blocks.size ≠ 0) (room : s.blocks.size < 2 ^ 31) (fits : Logic.Fits z) :
  Logic.Exec p (Logic.Indexed.Automatic.Site.localInt s.id loc z) s.before (s.install (s.liveInt z))

Theseus.Logic.Indexed.Automatic.Site.intIssue {s : Logic.Indexed.Automatic.Site} {z : Int} {γ : Iris.GName}
  (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
  Logic.Indexed.heap γ s.before ⊢
    |==>
      (Logic.Indexed.heap γ (s.install (s.liveInt z)) ∗
        Logic.Indexed.owner γ s.blocks.size Storage.auto Ty.int 1 ∗ Logic.Indexed.slice γ s.addr 0 [z])

Theseus.Logic.Indexed.Automatic.Site.zeroIssue {s : Logic.Indexed.Automatic.Site} {n : Nat} {γ : Iris.GName}
  (nz : s.blocks.size ≠ 0) (runtime : s.before.constantFloor = none) :
  Logic.Indexed.heap γ s.before ⊢
    |==>
      (Logic.Indexed.heap γ (s.install (Logic.Indexed.Automatic.Site.active n ∅)) ∗
        Logic.Indexed.owner γ s.blocks.size Storage.auto Ty.int n ∗ Logic.Indexed.slice γ s.addr 0 (List.replicate n 0))

Theseus.Library.Method.prior {m : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg} {j : Nat}
  (lt : j < m.blocks.size) : (Library.Method.body cls a arg m).blocks[j]? = m.blocks[j]?

Theseus.Library.Method.runtime {m : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg}
  (ok : m.constantFloor = none) : (Library.Method.body cls a arg m).constantFloor = none

Theseus.Library.Method.slot {m : Memory} {cls : String} {a d : Addr} {arg : Library.Method.Arg} {b : Block} {g : Nat}
  {t : Ty} {w : Value} (h : Logic.Indexed.Slot m d b g t Phase.live w) :
  Logic.Indexed.Slot (Library.Method.body cls a arg m) d b g t Phase.live w

Theseus.Library.Method.put_body {m : Memory} {cls : String} {a d : Addr} {arg : Library.Method.Arg} {b : Block}
  {g : Nat} {t : Ty} {w z : Value} (h : Logic.Indexed.Slot m d b g t Phase.live w) :
  Logic.Indexed.put (Library.Method.body cls a arg m) d b z = Library.Method.body cls a arg (Logic.Indexed.put m d b z)

Theseus.Library.Method.receiver {m : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg}
  (distinct : arg.distinct) (nz : m.blocks.size ≠ 0) :
  have localMem := Library.Method.body cls a arg m;
  ∃ t, localMem.lookup "this" = Except.ok (Value.loc t) ∧ localMem.load (Value.loc t) = Except.ok (Value.ptr a)

Theseus.Library.Method.val {m : Memory} {cls : String} {a : Addr} {p : Program} {i : Info} {id : String} {x : Int}
  {j : Info} (ok : m.constantFloor = none) :
  have localMem := Library.Method.body cls a (Library.Method.Arg.val id x) m;
  Logic.Eval p (Expr.cast i "LValueToRValue" (Expr.var j id)) localMem (Value.num x) localMem

Theseus.Library.Method.ref {m : Memory} {cls : String} {a d : Addr} {id : String} :
  (Library.Method.body cls a (Library.Method.Arg.ref id d) m).lookup id = Except.ok (Value.loc d)

Theseus.Library.Method.enter {m : Memory} {cls fn : String} {a : Addr} {arg : Library.Method.Arg} {p : Program}
  {k : Code} {i : Info} {vs : Stack} {code : Stmt} {result : Ty} {order : List Nat} {args : Stack}
  (plain : isVirtual fn = false)
  (defn :
    List.find? (fun x => x.name == fn) p.funcs =
      some
        { name := fn, params := { id := "this", ty := (Ty.record cls).ptr } :: arg.params, result := result,
          body := code })
  (phase : Logic.Object.Ordinary k) (ok : m.constantFloor = none) (room : m.blocks.size + arg.cost ≤ 2 ^ 31)
  (valid : Library.Method.Arg.valid m arg) (root : m.mostDerived (Value.ptr a) = Except.ok (Value.loc a))
  (check : m.checkCall (Value.loc a) = Except.ok ()) (className : m.recordName (Value.ptr a) = Except.ok cls)
  (hd : gather order args = (Value.ptr a :: arg.values, vs)) :
  Logic.To p (State.live (Instr.invoke i fn order :: k) args m)
    (State.live (Instr.exec code :: Instr.endCall fn result :: k) vs (Library.Method.frame cls a arg m))

Theseus.Library.Method.leave {m : Memory} {cls : String} {a : Addr} {arg : Library.Method.Arg} {p : Program} {k : Code}
  {vs : Stack} :
  Logic.To p (State.live (Instr.leave :: k) vs (Library.Method.frame cls a arg m))
    (State.live k vs { blocks := Logic.Object.holes m.blocks arg.cost, scopes := m.scopes })

Theseus.Library.Queue.View.extend {s : Library.Queue.Site} {n : Nat} {m out : Memory} (V : Library.Queue.View)
  (h : V.live s n m) (keep : ∀ (j : Nat), j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
  (rt : out.constantFloor = none) : V.live s n out

Theseus.Library.Queue.View.afterPush {V : Library.Queue.View} {s t : Library.Queue.Site} {n N : Nat} {m out : Memory}
  {xs : List Int} (live : V.live t N m) (apart : Library.Queue.Apart s t) (same : s.base.block = t.base.block)
  (step : Logic.Indexed.Changes m out 2 (Library.Queue.pushWrites s n xs)) : V.live t N out

Theseus.Library.Queue.View.afterPop {V : Library.Queue.View} {s t : Library.Queue.Site} {N : Nat} {m out : Memory}
  {xs : List Int} {a : Addr} (live : V.live t N m) (apart : Library.Queue.Apart s t) (outside : t.outside a)
  (step : Logic.Indexed.Changes m out 1 (Library.Queue.popWrites s a xs)) : V.live t N out

Theseus.Library.Queue.Spec.push_frame {V : Library.Queue.View} {s t : Library.Queue.Site} {n N g G : Nat} {m : Memory}
  {xs ys : List Int} {p : Program} {x : Int} {self arg : Expr} {k : Code} {vs : Stack} {γ : Iris.GName} {w : Logic.Word}
  {Φ : Logic.Post} {i : Info} (spec : Library.Queue.Spec p V) (live : V.live s n m) (other : V.live t N m)
  (apart : Library.Queue.Apart s t) (same : s.base.block = t.base.block)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (argument : Logic.Eval p arg m (Value.num x) m)
  (fits : Logic.Fits x) (ok : Logic.Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live s n out →
        V.live t N out →
          Logic.Indexed.Changes m out 2 (Library.Queue.pushWrites s n xs) →
            Logic.Indexed.heap γ out ∗ V.own s g n γ (Library.Queue.pushes n xs x) ∗ V.own t G N γ ys ⊢
              Logic.wp p (State.live k (boolean (decide (xs.length < n)) :: vs) out) w Φ) :
  Logic.Indexed.heap γ m ∗ V.own s g n γ xs ∗ V.own t G N γ ys ⊢
    Logic.wp p (State.live (Instr.eval (Expr.call i Library.Queue.pushName [self, arg]) :: k) vs m) w Φ

Theseus.Library.Queue.Spec.pop_frame {V : Library.Queue.View} {s t : Library.Queue.Site} {n N g G : Nat} {m : Memory}
  {xs ys : List Int} {a : Addr} {p : Program} {old : Int} {self arg : Expr} {k : Code} {vs : Stack} {γ : Iris.GName}
  {w : Logic.Word} {Φ : Logic.Post} {i : Info} {h : Nat} (spec : Library.Queue.Spec p V) (live : V.live s n m)
  (other : V.live t N m) (apart : Library.Queue.Apart s t) (first : s.outside a) (second : t.outside a)
  (receiver : Logic.Eval p self m (Value.ptr s.loc) m) (argument : Logic.Eval p arg m (Value.loc a) m)
  (ok : Logic.Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live s n out →
        V.live t N out →
          Logic.Indexed.Changes m out 1 (Library.Queue.popWrites s a xs) →
            Logic.Indexed.heap γ out ∗
                V.own s g n γ xs.tail ∗ Library.Queue.output a h (Library.Queue.popped xs old) γ ∗ V.own t G N γ ys ⊢
              Logic.wp p (State.live k ((boolean !xs.isEmpty) :: vs) out) w Φ) :
  Logic.Indexed.heap γ m ∗ V.own s g n γ xs ∗ Library.Queue.output a h old γ ∗ V.own t G N γ ys ⊢
    Logic.wp p (State.live (Instr.eval (Expr.call i Library.Queue.popName [self, arg]) :: k) vs m) w Φ

Theseus.Library.Queue.Source.record_def {p : Program} (link : Header.Linked Library.Queue.library p) :
  List.find? (fun x => x.name == Library.Queue.cls) p.records = some Library.Queue.Source.record

Theseus.Library.Queue.Source.ctor_def {p : Program} (link : Header.Linked Library.Queue.library p) :
  List.find? (fun x => x.name == Library.Queue.ctorName) p.funcs = some Library.Queue.Source.ctor

Theseus.Library.Queue.Source.push_def {p : Program} (link : Header.Linked Library.Queue.library p) :
  List.find? (fun x => x.name == Library.Queue.pushName) p.funcs = some Library.Queue.Source.push

Theseus.Library.Queue.Source.pop_def {p : Program} (link : Header.Linked Library.Queue.library p) :
  List.find? (fun x => x.name == Library.Queue.popName) p.funcs = some Library.Queue.Source.pop

Theseus.Library.Queue.Source.size_def {p : Program} (link : Header.Linked Library.Queue.library p) :
  List.find? (fun x => x.name == Library.Queue.sizeName) p.funcs = some Library.Queue.Source.size

Theseus.Library.Queue.Field.apart {f g : Library.Queue.Field} (s : Library.Queue.Site) (ne : f ≠ g) :
  (f.addr s).block ≠ (g.addr s).block

Theseus.Library.Queue.Field.replace (f : Library.Queue.Field) (s : Library.Queue.Site) (v w : Value) :
  (have __src := f.block s v;
    { storage := __src.storage, phase := __src.phase, localDecl := __src.localDecl, owedAt := __src.owedAt,
      generation := __src.generation, ty := __src.ty, size := __src.size, fill := __src.fill,
      cells := (f.block s v).cells.insert 0 w, scalarPrefix := __src.scalarPrefix, variants := __src.variants,
      fields := __src.fields, position := __src.position, destructor := __src.destructor,
      recordBytes := __src.recordBytes, elements := __src.elements, pending := __src.pending,
      arraySite := __src.arraySite, rowSite := __src.rowSite, whole := __src.whole, derivedRoot := __src.derivedRoot,
      zeroed := __src.zeroed }) =
    f.block s w

Theseus.Library.Queue.Ready.of_layout {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (l : Library.Queue.Layout m s)
  (slots : ∀ (f : Library.Queue.Field), ∃ b, Logic.Indexed.Slot m (f.addr s) b 0 f.ty Phase.live (f.value s q)) :
  Library.Queue.Ready m s q

Theseus.Library.Queue.Ready.transport {m m' : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (h : Library.Queue.Ready m s q) (same : ∀ (j : Nat), s.root ≤ j → j ≤ s.root + 4 → m'.blocks[j]? = m.blocks[j]?)
  (runtime : m'.constantFloor = none) : Library.Queue.Ready m' s q

Theseus.Library.Queue.Ready.frame {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (h : Library.Queue.Ready m s q) {a : Addr} (outside : s.outside a) (b : Block) (v : Value) :
  Library.Queue.Ready (Logic.Indexed.put m a b v) s q

Theseus.Library.Queue.Ready.write {m : Memory} {s : Library.Queue.Site} {q r : Library.Circular.Buffer Int}
  (h : Library.Queue.Ready m s q) (f : Library.Queue.Field)
  (others : ∀ (g : Library.Queue.Field), g ≠ f → g.value s q = g.value s r) :
  Library.Queue.Ready (Logic.Indexed.put m (f.addr s) (f.image s q) (f.value s r)) s r

Theseus.Library.Queue.Layout.address {m : Memory} {s : Library.Queue.Site} (l : Library.Queue.Layout m s) :
  m.address (Value.loc s.loc) = Except.ok (Value.ptr s.loc)

Theseus.Library.Queue.Layout.member {m : Memory} {s : Library.Queue.Site} (l : Library.Queue.Layout m s)
  (f : Library.Queue.Field) : m.member (Value.loc s.loc) f.id = Except.ok (Value.loc (f.addr s))

Theseus.Library.Queue.Inside.field {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (h : Library.Queue.Inside m s q) (site : String) (f : Library.Queue.Field) :
  Logic.Eval p (Library.Queue.Source.field site f.id f.ty) m (Value.loc (f.addr s)) m

Theseus.Library.Queue.Inside.read {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (h : Library.Queue.Inside m s q) (site : String) (f : Library.Queue.Field) :
  Logic.Eval p (Library.Queue.Source.readField site f.id f.ty) m (f.value s q) m
```

## FIFO implementation and source call sites

```lean
Theseus.Library.Queue.Inside.tail {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {n : Nat} {xs : List Int} (h : Library.Queue.Inside m s q) (rep : Library.Circular.Represents q n xs)
  (limit : n ≤ 1073741824) (room : xs.length < n) :
  Logic.Eval p Library.Queue.Source.tail m (Value.num ↑(Library.Circular.slot q.capacity q.head q.count)) m

Theseus.Library.Queue.Inside.nextHead {p : Program} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int} (h : Library.Queue.Inside m s q)
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
  Logic.Eval p Library.Queue.Source.nextHead m (Value.num ↑q.advance.head) m

Theseus.Library.Queue.Inside.index {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {g j : Nat} {y : Int} {b : Block} (h : Library.Queue.Inside m s q) {e : Expr} (site : String)
  (idx : Logic.Eval p e m (Value.num ↑j) m) (cell : Logic.Indexed.Slot m (s.cell j) b g Ty.int Phase.live (Value.num y))
  (scalar : b.elements = none) : Logic.Eval p (Library.Queue.Source.index site e) m (Value.loc (s.cell j)) m

Theseus.Library.Queue.Inside.fillCell {p : Program} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {n g : Nat} {xs : List Int} {x y : Int} {b : Block} (h : Library.Queue.Inside m s q)
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n)
  (value : Logic.Eval p (Library.Queue.Source.readVar "15:39" "d6") m (Value.num x) m)
  (cell :
    Logic.Indexed.Slot m (s.cell (Library.Circular.slot q.capacity q.head q.count)) b g Ty.int Phase.live (Value.num y))
  (scalar : b.elements = none) : Logic.Exec p Library.Queue.Source.fill m (Library.Queue.fill m s q b x)

Theseus.Library.Queue.Inside.increase {p : Program} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int} (h : Library.Queue.Inside m s q)
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n) :
  Logic.Exec p Library.Queue.Source.increase m (Library.Queue.store m s q Library.Queue.Field.count (q.count + 1))

Theseus.Library.Queue.Inside.copy {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {g j : Nat} {x y : Int} {b c : Block} {a : Addr} (h : Library.Queue.Inside m s q)
  (out : m.lookup "d7" = Except.ok (Value.loc a)) (target : Logic.Indexed.Slot m a c j Ty.int Phase.live (Value.num y))
  (cell : Logic.Indexed.Slot m (s.cell q.head) b g Ty.int Phase.live (Value.num x)) (scalar : b.elements = none) :
  Logic.Exec p Library.Queue.Source.copy m (Logic.Indexed.put m a c (Value.num x))

Theseus.Library.Queue.Inside.advance {p : Program} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int} (h : Library.Queue.Inside m s q)
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
  Logic.Exec p Library.Queue.Source.advance m (Library.Queue.store m s q Library.Queue.Field.head q.advance.head)

Theseus.Library.Queue.Inside.decrease {p : Program} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {n : Nat} {xs : List Int} (h : Library.Queue.Inside m s (Library.Queue.moved q))
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
  Logic.Exec p Library.Queue.Source.decrease m
    (Library.Queue.store m s (Library.Queue.moved q) Library.Queue.Field.count q.advance.count)

Theseus.Library.Queue.Ready.pushed {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  (h : Library.Queue.Ready m s q) (b : Block) (x : Int) :
  Library.Queue.Ready (Library.Queue.pushAfter m s q b x) s (q.append x)

Theseus.Library.Queue.Ready.popped {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {a : Addr}
  (h : Library.Queue.Ready m s q) (outside : s.outside a) (c : Block) (x : Int) :
  Library.Queue.Ready (Library.Queue.popAfter m s q a c x) s q.advance

Theseus.Library.Queue.size {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {n : Nat} {xs : List Int}
  (link : Header.Linked Library.Queue.library p) (h : Library.Queue.Ready m s q)
  (rep : Library.Circular.Represents q n xs) (hd : gather order stack = ([Value.ptr s.loc], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Queue.sizeName order :: k) stack m)
    (State.live k (Value.num ↑xs.length :: vs) (Library.Queue.retired m 1))

Theseus.Library.Queue.push_full {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {n : Nat} {xs : List Int} {x : Int}
  (link : Header.Linked Library.Queue.library p) (h : Library.Queue.Ready m s q)
  (rep : Library.Circular.Represents q n xs) (full : xs.length = n)
  (hd : gather order stack = ([Value.ptr s.loc, Value.num x], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Queue.pushName order :: k) stack m)
    (State.live k (Value.num 0 :: vs) (Library.Queue.retired m 2))

Theseus.Library.Queue.push_success {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {n g : Nat} {xs : List Int} {x y : Int} {b : Block}
  (link : Header.Linked Library.Queue.library p) (h : Library.Queue.Ready m s q)
  (rep : Library.Circular.Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n)
  (cell :
    Logic.Indexed.Slot m (s.cell (Library.Circular.slot q.capacity q.head q.count)) b g Ty.int Phase.live (Value.num y))
  (scalar : b.elements = none) (hd : gather order stack = ([Value.ptr s.loc, Value.num x], vs))
  (phase : Logic.Object.Ordinary k) (space : m.blocks.size + 2 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Queue.pushName order :: k) stack m)
    (State.live k (Value.num 1 :: vs) (Library.Queue.pushAfter m s q b x))

Theseus.Library.Queue.pop_empty {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {n j : Nat} {y : Int} {a : Addr} {c : Block}
  (link : Header.Linked Library.Queue.library p) (h : Library.Queue.Ready m s q)
  (rep : Library.Circular.Represents q n []) (target : Logic.Indexed.Slot m a c j Ty.int Phase.live (Value.num y))
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc a], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Queue.popName order :: k) stack m)
    (State.live k (Value.num 0 :: vs) (Library.Queue.retired m 1))

Theseus.Library.Queue.pop_success {p : Program} {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code} {n g j : Nat} {xs : List Int} {x y : Int} {a : Addr}
  {b c : Block} (link : Header.Linked Library.Queue.library p) (h : Library.Queue.Ready m s q)
  (rep : Library.Circular.Represents q n (x :: xs)) (limit : n ≤ 1073741824)
  (cell : Logic.Indexed.Slot m (s.cell q.head) b g Ty.int Phase.live (Value.num x)) (scalar : b.elements = none)
  (target : Logic.Indexed.Slot m a c j Ty.int Phase.live (Value.num y)) (outside : s.outside a)
  (hd : gather order stack = ([Value.ptr s.loc, Value.loc a], vs)) (phase : Logic.Object.Ordinary k)
  (space : m.blocks.size + 1 ≤ 2 ^ 31) :
  Logic.To p (State.live (Instr.invoke i Library.Queue.popName order :: k) stack m)
    (State.live k (Value.num 1 :: vs) (Library.Queue.popAfter m s q a c x))

Theseus.Library.Queue.representation.exclusive {s : Library.Queue.Site} {n g : Nat} {γ : Iris.GName} {g' n' : Nat}
  {xs ys : List Int} : Library.Queue.representation s g n γ xs ∗ Library.Queue.representation s g' n' γ ys ⊢ False

Theseus.Library.Queue.representation.disjoint {s : Library.Queue.Site} {n g : Nat} {γ : Iris.GName}
  {t : Library.Queue.Site} {g' n' i j : Nat} {xs ys : List Int} (hi : i < n) (hj : j < n') :
  Library.Queue.representation s g n γ xs ∗ Library.Queue.representation t g' n' γ ys ⊢
    ⌜Logic.Indexed.advance s.base i ≠ Logic.Indexed.advance t.base j⌝

Theseus.Library.Queue.fields.ready {s : Library.Queue.Site} {m : Memory} {q : Library.Circular.Buffer Int}
  {γ : Iris.GName} (layout : Library.Queue.Layout m s) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ⊢ ⌜Library.Queue.Ready m s q⌝

Theseus.Library.Queue.fields.push {γ : Iris.GName} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} (ready : Library.Queue.Ready m s q) (x : Int) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Queue.store m s q Library.Queue.Field.count (q.count + 1)) ∗
        Library.Queue.fields γ s (q.append x))

Theseus.Library.Queue.fields.pop {γ : Iris.GName} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} (ready : Library.Queue.Ready m s q) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ⊢
    |==>
      (Logic.Indexed.heap γ
          (Library.Queue.store (Library.Queue.store m s q Library.Queue.Field.head q.advance.head) s
            (Library.Queue.moved q) Library.Queue.Field.count q.advance.count) ∗
        Library.Queue.fields γ s q.advance)

Theseus.Library.Queue.push_update {γ : Iris.GName} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {g : Nat} {y : Int} {b : Block} (ready : Library.Queue.Ready m s q)
  (atIndex : q.cells[Library.Circular.slot q.capacity q.head q.count]? = some y)
  (target :
    Logic.Indexed.Slot m (s.cell (Library.Circular.slot q.capacity q.head q.count)) b g Ty.int Phase.live (Value.num y))
  (x : Int) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ∗ Logic.Indexed.slice γ s.base g q.cells ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Queue.pushAfter m s q b x) ∗
        Library.Queue.fields γ s (q.append x) ∗ Logic.Indexed.slice γ s.base g (q.append x).cells)

Theseus.Library.Queue.pop_update {γ : Iris.GName} {m : Memory} {s : Library.Queue.Site}
  {q : Library.Circular.Buffer Int} {h : Nat} {y : Int} {a : Addr} {c : Block} (ready : Library.Queue.Ready m s q)
  (target : Logic.Indexed.Slot m a c h Ty.int Phase.live (Value.num y)) (outside : s.outside a) (x : Int) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ∗ Library.Queue.output a h y γ ⊢
    |==>
      (Logic.Indexed.heap γ (Library.Queue.popAfter m s q a c x) ∗
        Library.Queue.fields γ s q.advance ∗ Library.Queue.output a h x γ)

Theseus.Library.Queue.push_changes {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {n g : Nat}
  {xs : List Int} {y : Int} {b : Block} (ready : Library.Queue.Ready m s q) (room : xs.length < n)
  (target :
    Logic.Indexed.Slot m (s.cell (Library.Circular.slot q.capacity q.head q.count)) b g Ty.int Phase.live (Value.num y))
  (x : Int) : Logic.Indexed.Changes m (Library.Queue.pushAfter m s q b x) 2 (Library.Queue.pushWrites s n xs)

Theseus.Library.Queue.pop_changes {m : Memory} {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {h : Nat}
  {y : Int} {a : Addr} {c : Block} (ready : Library.Queue.Ready m s q)
  (target : Logic.Indexed.Slot m a c h Ty.int Phase.live (Value.num y)) (outside : s.outside a) (x : Int)
  (xs : List Int) :
  Logic.Indexed.Changes m (Library.Queue.popAfter m s q a c x) 1 (Library.Queue.popWrites s a (x :: xs))

Theseus.Library.Queue.size_spec {p : Program} (link : Header.Linked Library.Queue.library p) :
  Library.Queue.Size p Library.Queue.concrete

Theseus.Library.Queue.push_spec {p : Program} (link : Header.Linked Library.Queue.library p) :
  Library.Queue.Push p Library.Queue.concrete

Theseus.Library.Queue.pop_spec {p : Program} (link : Header.Linked Library.Queue.library p) :
  Library.Queue.Pop p Library.Queue.concrete

Theseus.Library.Queue.Client.Context.after {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j cost : Nat}
  {m out : Memory} {W : Nat → Prop} (h : Library.Queue.Client.Context d s j m)
  (step : Logic.Indexed.Changes m out cost W) : Library.Queue.Client.Context d s j out

Theseus.Library.Queue.Client.Context.actions {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j n : Nat}
  {m : Memory} {V : Library.Queue.View} {b : Block} (h : Library.Queue.Client.Context d s j m) (live : V.live s n m)
  (present : m.blocks[j]? = some (some b)) :
  m.actions = (if d.outFirst = true then [] else [("", Value.loc { block := j })]) ++ [("", Value.loc s.loc)]

Theseus.Library.Queue.Client.Test.resume {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site}
  {j n : Nat} {m : Memory} {t : Library.Queue.Client.Test} {xs : List Int} {old : Int} {k : Code} {b : Block}
  (valid : t.ok n xs old = true) (ctx : Library.Queue.Client.Context d s j m)
  (cell : Logic.Indexed.Slot m { block := j } b 0 Ty.int Phase.live (Value.num (t.value xs old))) :
  Logic.To p (State.live (t.tail d k) [boolean t.accepted] m) (State.live k [] m)

Theseus.Library.Queue.Client.perform {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site}
  {j n : Nat} {m : Memory} {V : Library.Queue.View} {t : Library.Queue.Client.Test} {xs : List Int} {old : Int}
  {γ : Iris.GName} {k : Code} {Φ : Logic.Post} (spec : Library.Queue.Spec p V) (live : V.live s n m)
  (ctx : Library.Queue.Client.Context d s j m) (ok : Logic.Object.Ordinary k) (valid : t.ok n xs old = true)
  (room : m.blocks.size + t.cost ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live s n out →
        Library.Queue.Client.Context d s j out →
          out.blocks.size = m.blocks.size + t.cost →
            Logic.Indexed.heap γ out ∗ Library.Queue.Client.rights γ V s n j (t.after n xs) (t.value xs old) ⊢
              Logic.wp p (State.live k [] out) [] Φ) :
  Logic.Indexed.heap γ m ∗ Library.Queue.Client.rights γ V s n j xs old ⊢
    Logic.wp p (State.live (Instr.exec (t.statement d) :: k) [] m) [] Φ
```

## Record ownership, FIFO histories and independent clients

```lean
Theseus.Logic.Batch.issue {xs : Logic.Batch} {γ : Iris.GName} {P Q : Logic.Facts}
  (unique : (List.map Prod.fst xs).Nodup) (valid : ∀ (k : Logic.Key) (e : Logic.Entry), (k, e) ∈ xs → Q k e)
  (fresh : ∀ (k : Logic.Key) (e : Logic.Entry), P k e → ¬k ∈ List.map Prod.fst xs)
  (preserve : ∀ (k : Logic.Key) (e : Logic.Entry), P k e → Q k e) :
  Logic.inventory γ P ⊢ |==> (Logic.inventory γ Q ∗ Logic.tickets γ xs)

Theseus.Logic.Batch.retire {xs : Logic.Batch} {γ : Iris.GName} {P Q : Logic.Facts}
  (preserve : ∀ (k : Logic.Key) (e : Logic.Entry), P k e → ¬k ∈ List.map Prod.fst xs → Q k e) :
  Logic.inventory γ P ∗ Logic.tickets γ xs ⊢ |==> Logic.inventory γ Q

Theseus.Library.Initializer.scalar {p : Program} {m mid out : Memory} {e : Expr} {target v : Value} {t : Ty}
  {id : String} (arg : Logic.Eval p e m v mid) (ty : Memory.scalarElement t = true)
  (simple :
    ∀ (k : Code) (vs : Stack),
      evalField none { id := id, ty := t } e k vs m =
        State.live (Instr.eval e :: Instr.initField e.info none { id := id, ty := t } :: k) vs m)
  (receiver : fieldOwner mid none = Except.ok target)
  (write : mid.initField target { id := id, ty := t } v = Except.ok out) :
  Logic.Exec p (Stmt.fieldInit { id := id, ty := t } e) m out

Theseus.Library.Initializer.two {p : Program} {m out : Memory} {l r : Expr} {x y : Value} {ctor : String} {i : Info}
  {k code : Code} {vs stack : Stack} (left : Logic.Eval p l m x m) (right : Logic.Eval p r m y m)
  (launch :
    ∀ (order : List Nat) (args : Stack),
      gather order args = ([x, y], vs) → launchCtor p i ctor order k args m false = State.live code stack out) :
  Logic.To p (State.live (Instr.eval (Expr.construct i ctor [l, r]) :: k) vs m) (State.live code stack out)

Theseus.Library.Queue.Fresh.reserve {f : Library.Queue.Fresh} (budget : f.bs.size + 8 ≤ 2 ^ 31) :
  f.before.reserveLocal f.binding = Except.ok (f.destination, f.site.loc)

Theseus.Library.Queue.Fresh.start {f : Library.Queue.Fresh} {n : Nat} {p : Program}
  (r : Logic.Indexed.Range f.before f.base n) (budget : f.bs.size + 8 ≤ 2 ^ 31) :
  f.destination.beginRecord Library.Queue.Source.record.fields (some Library.Queue.ty) p.records none none false
      (some f.site.loc) =
    Except.ok (f.started, Value.loc f.site.loc)

Theseus.Library.Queue.Fresh.init {f : Library.Queue.Fresh} {n : Nat} (r : Logic.Indexed.Range f.before f.base n)
  (u : Library.Queue.Field) :
  (f.stage n (u.number - 1)).initField (Value.loc f.site.loc) { id := u.id, ty := u.ty }
      (u.value f.site (Library.Circular.Buffer.borrow [] n)) =
    Except.ok (f.stage n u.number)

Theseus.Library.Queue.Fresh.init_body {p : Program} {f : Library.Queue.Fresh} {n : Nat}
  (r : Logic.Indexed.Range f.before f.base n) : Logic.Exec p Library.Queue.Source.ctor.body (f.stage n 0) (f.stage n 4)

Theseus.Library.Queue.Fresh.launch {p : Program} {f : Library.Queue.Fresh} {n : Nat}
  (link : Header.Linked Library.Queue.library p) (r : Logic.Indexed.Range f.before f.base n)
  (budget : f.bs.size + 8 ≤ 2 ^ 31) {i : Info} (type : i.ty = Library.Queue.ty) (k : Code) (vs : Stack)
  (order : List Nat) (args : Stack) (hd : gather order args = ([Value.ptr f.base, Value.num ↑n], vs)) :
  launchCtor p i Library.Queue.ctorName order (Instr.initLocal i f.binding f.site.loc :: k) args f.destination false =
    State.live (Instr.exec Library.Queue.Source.ctor.body :: f.continuation i k) vs (f.stage n 0)

Theseus.Library.Queue.Fresh.exec {p : Program} {f : Library.Queue.Fresh} {n : Nat} {i : Info} {arg cap : Expr}
  (link : Header.Linked Library.Queue.library p) (type : i.ty = Library.Queue.ty)
  (value : Logic.Eval p arg f.destination (Value.ptr f.base) f.destination)
  (count : Logic.Eval p cap f.destination (Value.num ↑n) f.destination) (r : Logic.Indexed.Range f.before f.base n)
  (budget : f.bs.size + 8 ≤ 2 ^ 31) : Logic.Exec p (f.stmt i arg cap) f.before (f.after n)

Theseus.Library.Queue.Fresh.constructed (f : Library.Queue.Fresh) (n : Nat) : Library.Queue.Constructed f (f.after n)

Theseus.Library.Queue.Fresh.ready {f : Library.Queue.Fresh} {n : Nat} (r : Logic.Indexed.Range f.before f.base n)
  (cells : List Int) : Library.Queue.Ready (f.after n) f.site (Library.Circular.Buffer.borrow cells n)

Theseus.Library.Queue.Fresh.after_range {f : Library.Queue.Fresh} {n : Nat}
  (r : Logic.Indexed.Range f.before f.base n) : Logic.Indexed.Range (f.after n) f.base n

Theseus.Library.Queue.Layout.destroy {p : Program} {k : Code} {vs : Stack} {m : Memory} {s : Library.Queue.Site}
  (l : Library.Queue.Layout m s) :
  ∃ out,
    Logic.To p (State.live (Instr.destroy "" (Value.loc s.loc) :: k) vs m) (State.live k vs out) ∧
      Library.Queue.Destroyed s m out

Theseus.Library.Queue.recordTickets.own {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {γ : Iris.GName} :
  Logic.tickets γ (Library.Queue.recordTickets s q) ⊣⊢ Library.Queue.fields γ s q ∗ Library.Queue.storage γ s

Theseus.Library.Queue.recordTickets.unique {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} :
  (List.map Prod.fst (Library.Queue.recordTickets s q)).Nodup

Theseus.Library.Queue.recordTickets.mem {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {k : Logic.Key} :
  k ∈ List.map Prod.fst (Library.Queue.recordTickets s q) ↔ s.ownsBlock k.fst ∧ k.snd ≤ 1 ∧ (k.fst = s.root → k.snd = 0)

Theseus.Library.Queue.recordTickets.valid {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  {k : Logic.Key} {e : Logic.Entry} (h : Library.Queue.Ready m s q) (mem : (k, e) ∈ Library.Queue.recordTickets s q) :
  Logic.Indexed.Valid m k e

Theseus.Library.Queue.recordTickets.complete {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {m : Memory}
  {k : Logic.Key} {e : Logic.Entry} (l : Library.Queue.Layout m s) (ok : Logic.Indexed.Valid m k e)
  (inside : s.ownsBlock k.fst) : k ∈ List.map Prod.fst (Library.Queue.recordTickets s q)

Theseus.Library.Queue.recordTickets.issue {q : Library.Circular.Buffer Int} {γ : Iris.GName} {out : Memory}
  {f : Library.Queue.Fresh} (init : Library.Queue.Constructed f out) (ready : Library.Queue.Ready out f.site q) :
  Logic.Indexed.heap γ f.before ⊢
    |==> (Logic.Indexed.heap γ out ∗ Library.Queue.fields γ f.site q ∗ Library.Queue.storage γ f.site)

Theseus.Library.Queue.recordTickets.retire {s : Library.Queue.Site} {q : Library.Circular.Buffer Int} {γ : Iris.GName}
  {m out : Memory} (l : Library.Queue.Layout m s) (d : Library.Queue.Destroyed s m out)
  (runtime : out.constantFloor = none) :
  Logic.Indexed.heap γ m ∗ Library.Queue.fields γ s q ∗ Library.Queue.storage γ s ⊢ |==> Logic.Indexed.heap γ out

Theseus.Library.Queue.construct_spec {p : Program} (link : Header.Linked Library.Queue.library p) :
  Library.Queue.Construct p Library.Queue.concrete

Theseus.Library.Queue.return_borrow {s : Library.Queue.Site} {n g : Nat} {m out : Memory} {γ : Iris.GName}
  {xs : List Int} (live : Library.Queue.Live s n m) (destroyed : Library.Queue.Destroyed s m out) :
  Logic.Indexed.heap γ m ∗ Library.Queue.representation s g n γ xs ⊢
    |==>
      (Logic.Indexed.heap γ out ∗
        ∃ cells, ⌜cells.length = n ∧ Logic.Indexed.Range out s.base n⌝ ∗ Logic.Indexed.slice γ s.base g cells)

Theseus.Library.Queue.destroy_spec (p : Program) : Library.Queue.Destroy p Library.Queue.concrete

Theseus.Library.Queue.implementation {p : Program} (link : Header.Linked Library.Queue.library p) :
  Library.Queue.Spec p Library.Queue.concrete

Theseus.Library.Queue.Trace.ordinary {p : Program} {V : Library.Queue.View} {s : Library.Queue.Site} {n : Nat}
  {a : Addr} {sc : List Scope} {k : Code} (d : Library.Queue.Trace.Inputs p V s n a sc) (ok : Logic.Object.Ordinary k)
  (ops : List Library.Queue.Trace.Op) : Logic.Object.Ordinary (List.flatMap d.code ops ++ k)

Theseus.Library.Queue.Trace.run {p : Program} {V : Library.Queue.View} {s : Library.Queue.Site} {n g h : Nat} {a : Addr}
  {sc : List Scope} {m : Memory} {γ : Iris.GName} {k : Code} {vs : Stack} {w : Logic.Word} {Φ : Logic.Post}
  {R : Logic.Assertion} {xs : List Int} {old : Int} {ops : List Library.Queue.Trace.Op} (spec : Library.Queue.Spec p V)
  (d : Library.Queue.Trace.Inputs p V s n a sc) (live : V.live s n m) (scope : m.scopes = sc) (outside : s.outside a)
  (ok : Logic.Object.Ordinary k) (legal : Library.Queue.Trace.Legal n xs old ops)
  (room : m.blocks.size + Library.Queue.Trace.budget ops ≤ 2 ^ 31)
  (next :
    ∀ (out : Memory),
      V.live s n out →
        Logic.Indexed.Changes m out (Library.Queue.Trace.budget ops) (Library.Queue.Trace.area s a) →
          have result := Library.history (Library.Fifo.step n) xs ops;
          Logic.Indexed.heap γ out ∗
              V.own s g n γ result.snd ∗
                Library.Queue.output a h (List.foldl Library.Queue.Trace.current old result.fst) γ ∗ R ⊢
            Logic.wp p (State.live k (List.foldl Library.Queue.Trace.record vs result.fst) out) w Φ) :
  Logic.Indexed.heap γ m ∗ V.own s g n γ xs ∗ Library.Queue.output a h old γ ∗ R ⊢
    Logic.wp p (State.live (List.flatMap d.code ops ++ k) vs m) w Φ

Theseus.Library.Queue.Client.start {p : Program} {d : Library.Queue.Client.Layout} {n : Nat} {answer : Int}
  {ss : List Stmt}
  (entry : initial p = State.live [Instr.exec (Stmt.block (d.array n :: ss)), Instr.endCall "main" Ty.int] [] { })
  (pos : 0 < n) (size : n ≤ 2 ^ 30)
  (next :
    ∀ (γ : Iris.GName),
      Logic.Indexed.heap γ (d.values n) ∗
          Logic.Indexed.slice γ (Logic.Indexed.Automatic.Site.addr d.dataSite) 0 (List.replicate n 0) ∗
            Logic.Indexed.owner γ d.dataSite.blocks.size Storage.auto Ty.int n ⊢
        Logic.wp p (State.live (Library.Queue.Client.rest ss) [] (d.values n)) [] (Library.Queue.Client.post answer)) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Queue.Client.declare {p : Program} {d : Library.Queue.Client.Layout} {row : Nat} {m : Memory}
  {γ : Iris.GName} {old : Int} {k : Code} {Φ : Logic.Post} {P F : Logic.Assertion} {s : Library.Queue.Client.Local}
  (id : s.id = d.out) (before : Logic.Indexed.Automatic.Site.before s = m) (runtime : m.constantFloor = none)
  (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2 ^ 31) (fits : Logic.Fits old)
  (next :
    Logic.Indexed.heap γ (Logic.Indexed.Automatic.Site.install s (Logic.Indexed.Automatic.Site.liveInt s old)) ∗
        P ∗
          Library.Queue.output { block := m.blocks.size } 0 old γ ∗
            Logic.Indexed.owner γ m.blocks.size Storage.auto Ty.int 1 ∗ F ⊢
      Logic.wp p (State.live k [] (Logic.Indexed.Automatic.Site.install s (Logic.Indexed.Automatic.Site.liveInt s old)))
        [] Φ) :
  Logic.Indexed.heap γ m ∗ P ∗ F ⊢ Logic.wp p (State.live (Instr.exec (d.scalar row old) :: k) [] m) [] Φ

Theseus.Library.Queue.Client.construct {p : Program} {d : Library.Queue.Client.Layout} {n row : Nat} {γ : Iris.GName}
  {k : Code} {V : Library.Queue.View} {f : Library.Queue.Fresh} {Φ : Logic.Post} {F : Logic.Assertion}
  (spec : Library.Queue.Spec p V) (prior : d.prior f n) (pos : 0 < n) (size : n ≤ 2 ^ 30)
  (next :
    ∀ (out : Memory),
      Library.Queue.Constructed f out →
        V.live f.site n out →
          Logic.Indexed.heap γ out ∗ V.own f.site 0 n γ [] ∗ F ⊢ Logic.wp p (State.live k [] out) [] Φ) :
  Logic.Indexed.heap γ f.before ∗
      Logic.Indexed.slice γ (Logic.Indexed.Automatic.Site.addr d.dataSite) 0 (List.replicate n 0) ∗ F ⊢
    Logic.wp p (State.live (Instr.exec (d.construct n row) :: k) [] f.before) [] Φ

Theseus.Library.Queue.Client.observe {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site}
  {j n : Nat} {m : Memory} {V : Library.Queue.View} {γ : Iris.GName} {xs : List Int} {ret : Library.Queue.Client.Return}
  {old : Int} (spec : Library.Queue.Spec p V) (live : V.live s n m) (ctx : Library.Queue.Client.Context d s j m)
  (room : m.blocks.size + ret.cost ≤ 2 ^ 31) :
  Logic.Indexed.heap γ m ∗ Library.Queue.Client.rights γ V s n j xs old ⊢
    Logic.wp p (State.live (Library.Queue.Client.rest [Stmt.ret (some (d.result ret))]) [] m) []
      (Library.Queue.Client.post (Library.Queue.Client.Return.answer xs old ret))

Theseus.Library.Queue.Client.destroyScalar {p : Program} {j : Nat} {m : Memory} {b : Block} {k : Code} {vs : Stack}
  (simple : Library.Queue.Client.Simple b) (nz : j ≠ 0) (present : m.blocks[j]? = some (some b)) :
  Logic.To p (State.live (Instr.destroy "" (Value.loc { block := j }) :: k) vs m)
    (State.live k vs (Library.Queue.Client.remove m j))

Theseus.Library.Queue.Client.sweep {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j n : Nat}
  {m out : Memory} {γ : Iris.GName} {cells : List Int} {answer old : Int} (h : Library.Queue.Client.Pending d s j m)
  (gone : Library.Queue.Destroyed s m out) (size : cells.length = n) :
  Logic.Indexed.heap γ out ∗
      Logic.Indexed.slice γ s.base 0 cells ∗
        Logic.Indexed.owner γ s.base.block Storage.auto Ty.int n ∗ Library.Queue.Client.kept γ d j old ⊢
    Logic.wp p (State.live Library.Queue.Client.expiry [Value.num answer] out) [] (Library.Queue.Client.post answer)

Theseus.Library.Queue.Client.destroy {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site}
  {j n : Nat} {m : Memory} {V : Library.Queue.View} {γ : Iris.GName} {xs : List Int} {answer old : Int}
  (spec : Library.Queue.Spec p V) (live : V.live s n m) (h : Library.Queue.Client.Pending d s j m) :
  Logic.Indexed.heap γ m ∗
      V.own s 0 n γ xs ∗
        Logic.Indexed.owner γ s.base.block Storage.auto Ty.int n ∗ Library.Queue.Client.kept γ d j old ⊢
    Logic.wp p (State.live (Library.Queue.Client.destroyQueue s) [Value.num answer] m) []
      (Library.Queue.Client.post answer)

Theseus.Library.Queue.Client.leave {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j n : Nat}
  {m : Memory} {V : Library.Queue.View} {answer : Int} {b : Block} (ctx : Library.Queue.Client.Context d s j m)
  (live : V.live s n m) (present : m.blocks[j]? = some (some b)) :
  Logic.To p (State.live Library.Queue.Client.returning [Value.num answer] m)
    (State.live (Library.Queue.Client.cleanup d s j) [Value.num answer] m)

Theseus.Library.Queue.Client.finish {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j n : Nat}
  {m : Memory} {V : Library.Queue.View} {γ : Iris.GName} {xs : List Int} {answer old : Int}
  (spec : Library.Queue.Spec p V) (live : V.live s n m) (ctx : Library.Queue.Client.Context d s j m) :
  Logic.Indexed.heap γ m ∗ Library.Queue.Client.rights γ V s n j xs old ⊢
    Logic.wp p (State.live Library.Queue.Client.returning [Value.num answer] m) [] (Library.Queue.Client.post answer)

Theseus.Library.Queue.Client.script {p : Program} {d : Library.Queue.Client.Layout} {s : Library.Queue.Site} {j n : Nat}
  {m : Memory} {V : Library.Queue.View} {γ : Iris.GName} {xs : List Int} {tests : List Library.Queue.Client.Test}
  {ret : Library.Queue.Client.Return} {answer old : Int} (spec : Library.Queue.Spec p V) (live : V.live s n m)
  (ctx : Library.Queue.Client.Context d s j m) (room : m.blocks.size + Library.Queue.Client.expense ret tests ≤ 2 ^ 31)
  (ok : Library.Queue.Client.valid n ret answer tests xs old = true) :
  Logic.Indexed.heap γ m ∗ Library.Queue.Client.rights γ V s n j xs old ⊢
    Logic.wp p (State.live (Library.Queue.Client.rest (Library.Queue.Client.body d tests ret)) [] m) []
      (Library.Queue.Client.post answer)

Theseus.Library.Queue.Client.verify {p : Program} {d : Library.Queue.Client.Layout} {n : Nat} {old answer : Int}
  {V : Library.Queue.View} {tests : List Library.Queue.Client.Test} {ret : Library.Queue.Client.Return}
  (spec : Library.Queue.Spec p V) (entry : Library.Queue.Client.Entry p d n old tests ret)
  (distinct : Library.Queue.Client.Distinct d) (positive : 0 < n) (size : n ≤ 2 ^ 30) (fits : Logic.Fits old)
  (room : 11 + Library.Queue.Client.expense ret tests ≤ 2 ^ 31)
  (ok : Library.Queue.Client.valid n ret answer tests [] old = true) :
  Logic.VerifiedMain p (fun x => x = answer) fun x => False

Theseus.Library.Queue.ClientA.caller {p : Program} {V : Library.Queue.View}
  (entry :
    Library.Queue.Client.Entry p Library.Queue.ClientA.source 3 123 Library.Queue.ClientA.checks
      (Library.Queue.Client.Return.size 18))
  (spec : Library.Queue.Spec p V) : Logic.VerifiedMain p (fun x => x = 0) fun x => False

Theseus.Library.Queue.ClientB.caller {p : Program} {V : Library.Queue.View}
  (entry :
    Library.Queue.Client.Entry p Library.Queue.ClientB.source 2 0 Library.Queue.ClientB.checks
      (Library.Queue.Client.Return.out 12))
  (spec : Library.Queue.Spec p V) : Logic.VerifiedMain p (fun x => x = 20) fun x => False

Theseus.Library.Queue.verifiedA : Logic.VerifiedMain Library.Queue.clientA (fun x => x = 0) fun x => False

Theseus.Library.Queue.verifiedB : Logic.VerifiedMain Library.Queue.clientB (fun x => x = 20) fun x => False

Theseus.Library.Queue.safeA : Library.Queue.Safe Library.Queue.clientA 0

Theseus.Library.Queue.safeB : Library.Queue.Safe Library.Queue.clientB 20

Theseus.Library.Queue.onlyA {o : Outcome} (path : OutcomeOf Library.Queue.clientA o) : o = Outcome.normal 0

Theseus.Library.Queue.onlyB {o : Outcome} (path : OutcomeOf Library.Queue.clientB o) : o = Outcome.normal 20

Theseus.Library.Queue.witnessA : OutcomeOf Library.Queue.clientA (Outcome.normal 0)

Theseus.Library.Queue.witnessB : OutcomeOf Library.Queue.clientB (Outcome.normal 20)

Theseus.Library.Queue.exactA (o : Outcome) : OutcomeOf Library.Queue.clientA o ↔ o = Outcome.normal 0

Theseus.Library.Queue.exactB (o : Outcome) : OutcomeOf Library.Queue.clientB o ↔ o = Outcome.normal 20

Theseus.Library.Queue.wrongB : ¬Logic.VerifiedMain Library.Queue.clientB (fun x => x = 30) fun x => False
```

## Composition and source rules

```lean
Theseus.Logic.Triple.lift {p : Program} {γ : Iris.GName} {m m' : Memory} {k : Code} {vs : Stack} {s : State}
  {P : Logic.Assertion} {Q : Logic.Ensures} {v : Logic.Word} {e : Logic.Exit}
  (path : Logic.Segment p s (Logic.resume k vs e m') v)
  (resources : Logic.world γ m ∗ P ⊢ |==> (Logic.world γ m' ∗ Q e m' v)) : Logic.Triple γ p s m P k vs Q

Theseus.Logic.Triple.use {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {s : State}
  {P : Logic.Assertion} {Q : Logic.Ensures} {w : Logic.Word} {Φ : Logic.Post} (proof : Logic.Triple γ p s m P k vs Q)
  (next :
    ∀ (e : Logic.Exit) (m' : Memory) (v : Logic.Word),
      Logic.world γ m' ∗ Q e m' v ⊢ Logic.wp p (Logic.resume k vs e m') (w ++ v) Φ) :
  Logic.world γ m ∗ P ⊢ Logic.wp p s w Φ

Theseus.Logic.Triple.inspect {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {s : State}
  {P : Logic.Assertion} {Q : Logic.Ensures} {φ : Prop} (read : Logic.world γ m ∗ P ⊢ ⌜φ⌝)
  (proof : φ → Logic.Triple γ p s m P k vs Q) : Logic.Triple γ p s m P k vs Q

Theseus.Logic.Triple.frame {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {s : State}
  {P : Logic.Assertion} {Q : Logic.Ensures} (proof : Logic.Triple γ p s m P k vs Q) (R : Logic.Assertion) :
  Logic.Triple γ p s m iprop(P ∗ R) k vs fun e out v => iprop(Q e out v ∗ R)

Theseus.Logic.Triple.consequence {p : Program} {γ : Iris.GName} {m : Memory} {k : Code} {vs : Stack} {s : State}
  {P P' : Logic.Assertion} {Q Q' : Logic.Ensures} (proof : Logic.Triple γ p s m P k vs Q) (pre' : P' ⊢ P)
  (post' : ∀ (e : Logic.Exit) (out : Memory) (v : Logic.Word), Q e out v ⊢ Q' e out v) : Logic.Triple γ p s m P' k vs Q'

Theseus.Logic.Action.bind {γ : Iris.GName} {p : Program} {s : State} {m mid out : Memory} {P Q R : Logic.Assertion}
  {k k' : Code} {vs vs' : Stack} {e e' : Logic.Exit} {u v : Logic.Word} (a : Logic.Action γ p s m P k vs e mid u Q)
  (b : Logic.Action γ p (Logic.resume k vs e mid) mid Q k' vs' e' out v R) :
  Logic.Action γ p s m P k' vs' e' out (u ++ v) R

Theseus.Logic.Call.handle {γ : Iris.GName} {p : Program} {i : Info} {name : String} {order : List Nat} {args vs : Stack}
  {m : Memory} {P : Logic.Assertion} {k : Code} {w : Logic.Word} {Φ : Logic.Post}
  {normal : Value → Memory → Logic.Word → Logic.Assertion}
  {raised : ExceptionObject → Memory → Logic.Word → Logic.Assertion}
  (spec : Logic.Call γ p i name order args m P k vs (Logic.exits normal raised)) (R : Logic.Assertion)
  (onReturn :
    ∀ (r : Value) (out : Memory) (v : Logic.Word),
      Logic.world γ out ∗ normal r out v ∗ R ⊢ Logic.wp p (Logic.resume k vs (Logic.Exit.value r) out) (w ++ v) Φ)
  (onThrow :
    ∀ (ex : ExceptionObject) (out : Memory) (v : Logic.Word),
      Logic.world γ out ∗ raised ex out v ∗ R ⊢ Logic.wp p (Logic.resume k vs (Logic.Exit.raised ex) out) (w ++ v) Φ) :
  Logic.world γ m ∗ P ∗ R ⊢ Logic.wp p (State.live (Instr.invoke i name order :: k) args m) w Φ

Theseus.Logic.ExprWP.load {p : Program} {m : Memory} {a : Addr} {g : Nat} {n : Int} {i : Info} {l : Expr}
  {γ : Iris.GName} (arg : Logic.Eval p l m (Value.loc a) m) :
  Logic.ExprWP γ p (Expr.cast i "LValueToRValue" l) m (Logic.point γ a g n) fun e out v =>
    iprop(⌜e = Logic.Exit.value (Value.num n) ∧ out = m ∧ v = []⌝ ∗ Logic.point γ a g n)

Theseus.Logic.ExprWP.assign {p : Program} {m : Memory} {a : Addr} {g : Nat} {n z : Int} {i : Info} {l r : Expr}
  {γ : Iris.GName} (rhs : Logic.Eval p r m (Value.num z) m) (lhs : Logic.Eval p l m (Value.loc a) m) :
  Logic.ExprWP γ p (Expr.binary i "=" l r) m (Logic.point γ a g n) fun e out v =>
    iprop(⌜e = Logic.Exit.value (Value.loc a) ∧ (∃ b, Logic.HasInt m a b n ∧ out = Logic.putInt m a b z) ∧ v = []⌝ ∗
        Logic.point γ a g z)

Theseus.Logic.ExprWP.frame {γ : Iris.GName} {p : Program} {m : Memory} {P : Logic.Assertion} {Q : Logic.Ensures}
  {e : Expr} (expr : Logic.ExprWP γ p e m P Q) (R : Logic.Assertion) :
  Logic.ExprWP γ p e m iprop(P ∗ R) fun e out v => iprop(Q e out v ∗ R)

Theseus.Logic.StmtWP.seq {γ : Iris.GName} {p : Program} {m : Memory} {P : Logic.Assertion} {Q : Logic.Ensures}
  {s t : Stmt} {M : Memory → Logic.Word → Logic.Assertion} (first : Logic.StmtWP γ p s m P (Logic.sequencePost M Q))
  (next : ∀ (mid : Memory) (u : Logic.Word), Logic.StmtWP γ p t mid (M mid u) fun e out v => Q e out (u ++ v)) :
  Logic.StmtWP γ p (Stmt.seq [s, t]) m P Q

Theseus.Logic.StmtWP.branch {γ : Iris.GName} {p : Program} {m : Memory} {P : Logic.Assertion} {Q : Logic.Ensures}
  {s t : Stmt} {e : Expr} {b : Bool} (test : Logic.Eval p e m (boolean b) m) (yes : b = true → Logic.StmtWP γ p s m P Q)
  (no : b = false → Logic.StmtWP γ p t m P Q) : Logic.StmtWP γ p (Stmt.branch e s t) m P Q

Theseus.Logic.StmtWP.ret {γ : Iris.GName} {p : Program} {m : Memory} {P : Logic.Assertion} {Q : Logic.Ensures}
  {e : Expr} (expr : Logic.ExprWP γ p e m P (Logic.returnPost Q)) : Logic.StmtWP γ p (Stmt.ret (some e)) m P Q

Theseus.Logic.StmtWP.frame {γ : Iris.GName} {p : Program} {m : Memory} {P : Logic.Assertion} {Q : Logic.Ensures}
  {s : Stmt} (stmt : Logic.StmtWP γ p s m P Q) (R : Logic.Assertion) :
  Logic.StmtWP γ p s m iprop(P ∗ R) fun e out v => iprop(Q e out v ∗ R)

Theseus.Logic.wp_loop_head {p : Program} {test : Expr} {body inc : Stmt} {k : Code} {vs : Stack} {m : Memory} {n : Nat}
  {w : Logic.Word} {Φ : Logic.Post} (I : Nat → Memory → Prop) (P : Nat → Memory → Logic.Assertion)
  (zero : ∀ (m : Memory), I 0 m → P 0 m ⊢ Logic.wp p (State.live (loopTest test body inc ++ k) vs m) w Φ)
  (positive :
    ∀ (r : Nat) (m : Memory),
      I (r + 1) m →
        Logic.To p (State.live (loopTest test body inc ++ k) vs m) (State.live (loopBody test body inc ++ k) vs m))
  (preserve :
    ∀ (r : Nat) (m : Memory),
      I (r + 1) m →
        (∀ (m' : Memory), I r m' → P r m' ⊢ Logic.wp p (State.live (loopTest test body inc ++ k) vs m') w Φ) →
          P (r + 1) m ⊢ Logic.wp p (State.live (loopBody test body inc ++ k) vs m) w Φ)
  (h : I n m) : P n m ⊢ Logic.wp p (State.live (loopTest test body inc ++ k) vs m) w Φ

Theseus.Logic.call_frame {γ : Iris.GName} {p : Program} {i : Info} {name : String} {order : List Nat} {args vs : Stack}
  {m : Memory} {P : Logic.Assertion} {k : Code} {Q : Logic.Ensures}
  (proof : Logic.Call γ p i name order args m P k vs Q) (R : Logic.Assertion) :
  Logic.Call γ p i name order args m iprop(P ∗ R) k vs fun e out v => iprop(Q e out v ∗ R)

Theseus.Logic.Linked.close {E goal : Prop} (env : Logic.Linked E) (client : E → goal) : goal

Theseus.Logic.RefSpec.prove {p : Program} {name id : String} {n z r : Int} {ss : List Stmt}
  (lookup :
    List.find? (fun x => x.name == Logic.refName name) p.funcs =
      some
        { name := Logic.refName name, params := [{ id := id, ty := Ty.int, isRef := true }], result := Ty.int,
          body := Stmt.block ss })
  (free : id ≠ "this") (direct : isVirtual (Logic.refName name) = false) (body : Logic.Source.Body p id n ss z r) :
  Logic.RefSpec p name n z r

Theseus.Logic.RefSpec.frame {p : Program} {name : String} {n z r : Int} (spec : Logic.RefSpec p name n z r)
  (γ : Iris.GName) (i : Info) (k : Code) (vs : Stack) (m : Memory) (a : Addr) (g : Nat) (hc : Logic.Canonical m a n)
  (R : Logic.Assertion) :
  Logic.Call γ p i (Logic.refName name) [0] (Value.loc a :: vs) m iprop(Logic.point γ a g n ∗ R) k vs fun e out v =>
    iprop(Logic.refPost γ a g m n z r e out v ∗ R)

Theseus.Logic.Source.Body.branch {id : String} {n z r : Int} {p : Program} {yes no : Stmt} {ss : List Stmt} {e : Expr}
  {P : Prop} (test : Logic.Source.Test p (Logic.Source.single id n) e P)
  (hit : P → Logic.Source.Body p id n (yes :: ss) z r) (miss : ¬P → Logic.Source.Body p id n (no :: ss) z r) :
  Logic.Source.Body p id n (Stmt.branch e yes no :: ss) z r

Theseus.Logic.Source.Updates.assign {id : String} {n z : Int} {p : Program} {i j : Info} {e : Expr}
  (rhs : Logic.Source.Reads p (Logic.Source.single id n) e z) :
  Logic.Source.Updates p id n (Stmt.eval (Expr.binary i "=" (Expr.var j id) e)) z

Theseus.Logic.Source.Updates.inc {id : String} {n : Int} {p : Program} {i j : Info} {post : Bool} (ty : i.ty = Ty.int)
  (bound : Logic.Fits (n + 1)) :
  Logic.Source.Updates p id n (Stmt.eval (Expr.unary i "++" post (Expr.var j id))) (n + 1)

Theseus.Logic.Source.Updates.dec {id : String} {n : Int} {p : Program} {i j : Info} {post : Bool} (ty : i.ty = Ty.int)
  (bound : Logic.Fits (n - 1)) :
  Logic.Source.Updates p id n (Stmt.eval (Expr.unary i "--" post (Expr.var j id))) (n - 1)

Theseus.Logic.Source.Body.retInc {id : String} {n : Int} {p : Program} {i j cast : Info} (ty : i.ty = Ty.int)
  (bound : Logic.Fits (n + 1)) :
  Logic.Source.Body p id n [Stmt.ret (some (Expr.cast cast "LValueToRValue" (Expr.unary i "++" false (Expr.var j id))))]
    (n + 1) (n + 1)

Theseus.Logic.Source.Body.retPostInc {id : String} {n z r : Int} {p : Program} {i j : Info} (ty : i.ty = Ty.int)
  (bound : Logic.Fits (n + 1)) (store : n + 1 = z) (result : n = r) :
  Logic.Source.Body p id n [Stmt.ret (some (Expr.unary i "++" true (Expr.var j id)))] z r

Theseus.Logic.Source.Main.call {p : Program} {id name x : String} {i j : Info} {m mid dest : Memory} {a d : Addr}
  {n z r answer : Int} {ss : List Stmt} {b : Block} (spec : Logic.RefSpec p name n z r)
  (reserve : m.reserveLocal { id := id, ty := Ty.int } = Except.ok (mid, d))
  (arg : mid.lookup x = Except.ok (Value.loc a)) (live : Logic.HasInt mid a b n)
  (shape : b.cells = ∅.insert 0 (Value.num n))
  (init : (Logic.putInt mid a b z).initScalar d (Value.num r) = Except.ok dest)
  (rest : Logic.Source.Resume p dest a b.generation z Logic.Source.Kept.empty ss answer) :
  Logic.Source.Main p m
    (Stmt.seq [Stmt.decl { id := id, ty := Ty.int } (Expr.call i (Logic.refName name) [Expr.var j x])] :: ss) answer

Theseus.Logic.Source.Main.callFrame {p : Program} {id name x : String} {i j : Info} {m mid dest : Memory} {a d : Addr}
  {n z r answer : Int} {ss : List Stmt} {b c : Block} (spec : Logic.RefSpec p name n z r)
  (localVar : Logic.Source.Local) {P : Iris.GName → Addr → Nat → Int → Logic.Assertion}
  (rep : Logic.Source.Represents P localVar.value)
  (reserve : m.reserveLocal { id := id, ty := Ty.int } = Except.ok (mid, d))
  (arg : mid.lookup x = Except.ok (Value.loc a)) (live : Logic.HasInt mid a b n)
  (shape : b.cells = ∅.insert 0 (Value.num n)) (framed : Logic.HasInt mid localVar.addr c localVar.value)
  (ne : a.block ≠ localVar.addr.block) (init : (Logic.putInt mid a b z).initScalar d (Value.num r) = Except.ok dest)
  (rest :
    Logic.Source.Resume p dest a b.generation z (Logic.Source.Kept.localInt localVar c.generation rep) ss answer) :
  Logic.Source.Main p m
    (Stmt.seq [Stmt.decl { id := id, ty := Ty.int } (Expr.call i (Logic.refName name) [Expr.var j x])] :: ss) answer

Theseus.Logic.Source.init_world {m dest : Memory} {d : Addr} {r : Int} {γ : Iris.GName}
  (init : m.initScalar d (Value.num r) = Except.ok dest) : Logic.world γ m ⊢ Logic.world γ dest

Theseus.Logic.Source.Resume.call {p : Program} {id name x : String} {i j : Info} {m mid dest : Memory} {a d : Addr}
  {n z r answer : Int} {ss : List Stmt} {b : Block} {F : Logic.Source.Kept} {g : Nat} {v : Int}
  (spec : Logic.RefSpec p name v z r) (value : n = v)
  (reserve : m.reserveLocal { id := id, ty := Ty.int } = Except.ok (mid, d)) (runtime : mid.constantFloor = none)
  (arg : mid.lookup x = Except.ok (Value.loc a)) (live : Logic.HasInt mid a b n) (same : b.generation = g)
  (shape : b.cells = ∅.insert 0 (Value.num n))
  (init : (Logic.putInt mid a b z).initScalar d (Value.num r) = Except.ok dest)
  (rest : Logic.Source.Resume p dest a g z F ss answer) :
  Logic.Source.Resume p m a g n F
    (Stmt.seq [Stmt.decl { id := id, ty := Ty.int } (Expr.call i (Logic.refName name) [Expr.var j x])] :: ss) answer

Theseus.Logic.Source.Resume.finish {p : Program} {m : Memory} {a : Addr} {n answer : Int} {ss : List Stmt}
  {F : Logic.Source.Kept} {g : Nat} (rest : F.fact m → Logic.Source.Finish p m ss answer) :
  Logic.Source.Resume p m a g n F ss answer

Theseus.Logic.Source.Reads.kept {p : Program} {id : String} {i j : Info} {m : Memory} {a : Addr} {n : Int} {cgen : Nat}
  (ok : ∃ cell, Logic.HasInt m a cell n ∧ cell.generation = cgen) (lookup : m.lookup id = Except.ok (Value.loc a)) :
  Logic.Source.Reads p (Logic.Source.Access m) (Expr.cast i "LValueToRValue" (Expr.var j id)) n

Theseus.Logic.Source.Finish.ret {p : Program} {m : Memory} {z answer : Int} {e : Expr}
  (read : Logic.Source.Reads p (Logic.Source.Access m) e z) (eq : z = answer) (empty : m.actions = [])
  (outer : m.leave.actions = []) : Logic.Source.Finish p m [Stmt.ret (some e)] answer
```

## Integer contracts and shared loop

```lean
Theseus.Logic.bump_body {p : Program} {id file : String}
  (defn : List.find? (fun x => x.name == "_Z4bumpRi") p.funcs = some (Logic.bumpDef id file)) (method : id ≠ "this") :
  Logic.Bump p

Theseus.Logic.prefix_body {p : Program} {id file : String}
  (defn : List.find? (fun x => x.name == "_Z4bumpRi") p.funcs = some (Logic.prefixDef id file)) (method : id ≠ "this") :
  Logic.Bump p

Theseus.Logic.bump_spec {p : Program} (body : Logic.Bump p) : Logic.BumpSpec p

Theseus.Logic.reference_bump : Logic.Bump Logic.reference

Theseus.Logic.many_bump : Logic.Bump Logic.bumpMany

Theseus.Logic.restore_bump : Logic.Bump Logic.restore

Theseus.Logic.prefix_bump : Logic.Bump Logic.bumpManyPrefix

Theseus.Logic.reference_client (spec : Logic.BumpSpec Logic.reference) :
  Logic.VerifiedMain Logic.reference (fun x => x = 82) fun x => False

Theseus.Logic.reference_verified : Logic.VerifiedMain Logic.reference (fun x => x = 82) fun x => False

Theseus.Logic.many_body (h : Logic.Bump Logic.bumpMany) : Logic.Many

Theseus.Logic.counted_loop {p : Program} {d : Logic.ManyProof.Source} {n count z : Int} (defn : d.Matches p)
  (fits : Logic.Fits n) (nonneg : 0 ≤ count) (bound : count ≤ 2147483647) (I : Nat → Int) (start : I count.toNat = n)
  (finish : I 0 = z) (step : ∀ (r : Nat), ↑(r + 1) ≤ count → Logic.RefEffect p d.callee (I (r + 1)) (I r)) :
  Logic.CountEffect p d.fn n count z

Theseus.Logic.counted_loop_canonical {p : Program} {d : Logic.ManyProof.Source} {n count z : Int} (defn : d.Matches p)
  (fits : Logic.Fits n) (nonneg : 0 ≤ count) (bound : count ≤ 2147483647) (I : Nat → Int) (start : I count.toNat = n)
  (finish : I 0 = z) (step : ∀ (r : Nat), ↑(r + 1) ≤ count → Logic.CanonicalRefEffect p d.callee (I (r + 1)) (I r)) :
  Logic.CountEffect p d.fn n count z

Theseus.Logic.counted_main {p : Program} {d : Logic.IntClients.MainSource} {z : Int} {Q : Int → Prop}
  (defn : d.Matches p) (nfit : Logic.Fits d.n) (kfit : Logic.Fits d.k) (effect : Logic.CountEffect p d.fn d.n d.k z)
  (fits : Logic.Fits (z + d.k)) (ret : Q (z + d.k)) : Logic.VerifiedMain p Q fun x => False

Theseus.Logic.LoopSyntax.check {p : Program} {fn callee : String} (direct : isVirtual (Logic.countedName fn) = false)
  (plain : (Logic.loopMeta p fn).x ≠ "this") (distinct : (Logic.loopMeta p fn).x ≠ (Logic.loopMeta p fn).count)
  (code : (Logic.loopSource p fn callee direct plain distinct).Matches p) : Logic.LoopSyntax p fn callee

Theseus.Logic.LoopMainSyntax.check {p : Program} {fn : String} {n k : Int}
  (xc : (Logic.mainMeta p).x ≠ (Logic.mainMeta p).count) (xy : (Logic.mainMeta p).x ≠ (Logic.mainMeta p).result)
  (cy : (Logic.mainMeta p).count ≠ (Logic.mainMeta p).result)
  (code : (Logic.countMainSource p fn n k xc xy cy).Matches p) : Logic.LoopMainSyntax p fn n k

Theseus.Logic.many_spec {p : Program} (source : Logic.LoopSyntax p "bump_many" "bump") (bump : Logic.BumpSpec p) :
  Logic.ManySpec p

Theseus.Logic.many_client {p : Program} (source : Logic.LoopMainSyntax p "bump_many" 38 2) (loop : Logic.ManySpec p) :
  Logic.VerifiedMain p (fun z => z = 42) fun x => False

Theseus.Logic.many_client_at {p : Program} {n k : Int} (source : Logic.LoopMainSyntax p "bump_many" n k)
  (domain : Logic.Fits n ∧ 0 ≤ k ∧ k ≤ 2147483647 ∧ Logic.Fits (n + k) ∧ Logic.Fits (n + 2 * k))
  (loop : Logic.ManySpec p) : Logic.VerifiedMain p (fun z => z = n + 2 * k) fun x => False

Theseus.Logic.loop_spec : Logic.ManySpec Logic.bumpMany

Theseus.Logic.prefix_loop_spec : Logic.ManySpec Logic.bumpManyPrefix

Theseus.Logic.bumpMany_verified : Logic.VerifiedMain Logic.bumpMany (fun x => x = 42) fun x => False

Theseus.Logic.bumpManyPrefix_verified : Logic.VerifiedMain Logic.bumpManyPrefix (fun x => x = 42) fun x => False
```

## RAII and exceptions

```lean
Theseus.Logic.Segment.enterDestructor {p : Program} {k code : Code} {vs stack : Stack} {m out : Memory} {a : Addr}
  {name : String} {before after : Block} (present : m.blocks[a.block]? = some (some before))
  (live : before.phase = Phase.live) (named : name.isEmpty = false)
  (launch : autoDestroy p name (Value.loc a) k vs m = State.live code stack out)
  (still : out.blocks[a.block]? = some (some after)) (during : after.phase = Phase.destroying) :
  Logic.Segment p (State.live (Instr.destroy name (Value.loc a) :: k) vs m) (State.live code stack out)
    [RollbackTrace.Event.entered { addr := a, generation := before.generation, dtor := name }]

Theseus.Logic.To.raiseInt {p : Program} {k : Code} {vs : Stack} {i : Info} {m mid out : Memory} {v : Value} {e : Expr}
  {n : Int} (arg : Logic.Eval p e m (Value.num n) mid) (ty : e.info.ty = Ty.int) (runtime : mid.inConstant = false)
  (alloc : mid.newException Ty.int (Value.num n) = Except.ok (out, v))
  (allowed : escapesCleanup { ty := Ty.int, loc := v } k = false) :
  Logic.To p (State.live (Instr.eval (Expr.raise i (some e)) :: k) vs m)
    (State.live (Instr.propagate { ty := Ty.int, loc := v } :: k) vs out)

Theseus.Logic.Arguments.catchInt {p : Program} {m out : Memory} {v : Value} {s : Stmt} {k : Code} {vs saved : Stack}
  {id : String} {ex : ExceptionObject} (ty : ex.ty = Ty.int) (read : m.load ex.loc = Except.ok v)
  (bind : m.enter.bind id false v (some Ty.int) = Except.ok out) :
  Logic.To p (State.live (Instr.propagate ex :: Instr.handler [(some { id := id, ty := Ty.int }, s)] saved :: k) vs m)
    (State.live (Instr.exec s :: Instr.leave :: Instr.endCatch ex :: k) saved out)

Theseus.Logic.Arguments.call3 {p : Program} {m mid out : Memory} {i : Info} {ref first second : Expr} {f : String}
  {k : Code} {vs : Stack} {C : State → Prop} {u v w : Value} (compose : ∀ (s t : State), Logic.To p s t → C t → C s)
  (split :
    (∀ (u : State),
        Step p Policy.all (State.live (Instr.eval (Expr.call i f [ref, first, second]) :: k) vs m) u → C u) →
      C (State.live (Instr.eval (Expr.call i f [ref, first, second]) :: k) vs m))
  (before : Logic.Eval p ref m u m) (between : Logic.Eval p ref mid u mid) (after : Logic.Eval p ref out u out)
  (f₀ : Logic.Eval p first m v mid) (s₀ : Logic.Eval p second m v mid) (f₁ : Logic.Eval p first mid w out)
  (s₁ : Logic.Eval p second mid w out)
  (post :
    ∀ (order : List Nat) (args : Stack),
      gather order args = ([u, v, w], vs) ∨ gather order args = ([u, w, v], vs) →
        C (State.live (Instr.invoke i f order :: k) args out)) :
  C (State.live (Instr.eval (Expr.call i f [ref, first, second]) :: k) vs m)

Theseus.Logic.Guard.constructor_body : Logic.Guard.Constructor

Theseus.Logic.Guard.destructor_body : Logic.Guard.Destructor

Theseus.Logic.Guard.constructor_spec (body : Logic.Guard.Constructor) : Logic.Guard.ConstructorSpec

Theseus.Logic.Guard.destructor_spec (body : Logic.Guard.Destructor) : Logic.Guard.DestructorSpec

Theseus.Logic.Guard.ObligationAt.fields {l : Logic.Guard.Layout} {m : Memory} {n : Int}
  (h : Logic.Guard.ObligationAt l m n) :
  m.member (Value.loc (Logic.Guard.addr l.root)) "d2" = Except.ok (Value.loc l.ref) ∧
    m.member (Value.loc (Logic.Guard.addr l.root)) "d3" = Except.ok (Value.loc (Logic.Guard.addr l.copy))

Theseus.Logic.Guard.GuardRep.exclusive {γ : Iris.GName} {l : Logic.Guard.Layout} {n : Int} {m : Memory}
  {l' : Logic.Guard.Layout} {n' : Int} {m' : Memory} (same : l.copy = l'.copy) :
  Logic.Guard.GuardRep γ l m n ∗ Logic.Guard.GuardRep γ l' m' n' ⊢ False

Theseus.Logic.Guard.GuardRep.invalidated {γ : Iris.GName} {l : Logic.Guard.Layout} {n : Int} {m out : Memory}
  (dead : out.blocks[l.copy]? = some none) : Logic.world γ out ∗ Logic.Guard.GuardRep γ l m n ⊢ False

Theseus.Logic.Guard.GuardRep.after_write {γ : Iris.GName} {l : Logic.Guard.Layout} {n : Int} {m : Memory} (b : Block)
  (v : Int) : Logic.Guard.GuardRep γ l m n ⊢ Logic.Guard.GuardRep γ l (Logic.putInt m l.ref b v) n

Theseus.Logic.Guard.guard_after_bump (c : Logic.Guard.Caller) (n a b : Int) (γ : Iris.GName) :
  Logic.Guard.guardOwn γ (Logic.Guard.localMem c n a b n Logic.Guard.reserved) n ⊢
    Logic.Guard.guardOwn γ (Logic.Guard.localMem c n a b (n + 1) Logic.Guard.reserved) n

Theseus.Logic.Guard.guard_invalidated (c : Logic.Guard.Caller) (n a b v : Int) (u : Bool) (γ : Iris.GName) :
  Logic.world γ (Logic.Guard.destroyed c n a b v u) ∗ Logic.Guard.guardOwn γ (Logic.Guard.owed c n a b v u) n ⊢ False

Theseus.Logic.Guard.attempt_iris (ctor : Logic.Guard.ConstructorSpec) (dtor : Logic.Guard.DestructorSpec)
  (bump : Logic.BumpSpec Logic.restore) : Logic.Guard.AttemptSpec

Theseus.Logic.Guard.attempt_machine : Logic.Guard.Attempt

Theseus.Logic.Guard.attempt_prefix (spec : Logic.Guard.Attempt) (i : Info) (order : List Nat) (args : Stack) (k : Code)
  (vs : Stack) (c : Logic.Guard.Caller) (n a b : Int)
  (argsOK : gather order args = ([Value.loc Logic.Guard.x, Value.num a, Value.num b], vs))
  (allowed : escapesCleanup Logic.Guard.ex k = false) (fit : Logic.Fits n) (room : n < 2147483647) (ha : Logic.Fits a)
  (hb : Logic.Fits b) {v : List RollbackTrace.Event} {u : State}
  (run :
    RollbackTrace.Walk Logic.restore Policy.all (State.live (Instr.invoke i Logic.Guard.fn order :: k) args (c.mem n)) v
      u) :
  v = [] ∧ Logic.Segment Logic.restore u (Logic.Guard.resume c n a b k vs) [Logic.Guard.event] ∨
    v = [Logic.Guard.event] ∧ Logic.To Logic.restore u (Logic.Guard.resume c n a b k vs) ∨
      RollbackTrace.Walk Logic.restore Policy.all (State.live (Instr.invoke i Logic.Guard.fn order :: k) args (c.mem n))
          [Logic.Guard.event] (Logic.Guard.resume c n a b k vs) ∧
        ∃ rest,
          v = [Logic.Guard.event] ++ rest ∧
            RollbackTrace.Walk Logic.restore Policy.all (Logic.Guard.resume c n a b k vs) rest u

Theseus.Logic.Guard.attempt_complete (spec : Logic.Guard.Attempt) (i : Info) (order : List Nat) (args : Stack)
  (k : Code) (vs : Stack) (c : Logic.Guard.Caller) (n a b : Int)
  (argsOK : gather order args = ([Value.loc Logic.Guard.x, Value.num a, Value.num b], vs))
  (allowed : escapesCleanup Logic.Guard.ex k = false) (fit : Logic.Fits n) (room : n < 2147483647) (ha : Logic.Fits a)
  (hb : Logic.Fits b) {v : List RollbackTrace.Event} {o : Outcome}
  (run :
    RollbackTrace.Walk Logic.restore Policy.all (State.live (Instr.invoke i Logic.Guard.fn order :: k) args (c.mem n)) v
      (State.final o)) :
  ∃ code stack m rest,
    RollbackTrace.Walk Logic.restore Policy.all (State.live (Instr.invoke i Logic.Guard.fn order :: k) args (c.mem n))
        [Logic.Guard.event] (State.live code stack m) ∧
      v = [Logic.Guard.event] ++ rest ∧
        RollbackTrace.Walk Logic.restore Policy.all (State.live code stack m) rest (State.final o) ∧
          m.load (Value.loc Logic.Guard.x) = Except.ok (Value.num n) ∧
            m.blocks[Logic.Guard.obj.block]? = some none ∧
              m.blocks[Logic.Guard.saved.block]? = some none ∧
                if a < b then
                  code = Instr.propagate Logic.Guard.ex :: k ∧
                    stack = vs ∧ m.load Logic.Guard.ex.loc = Except.ok (Value.num (n + 1))
                else code = k ∧ stack = Value.num (n + 1) :: vs

Theseus.Logic.Guard.attempt_verified : Logic.Guard.AttemptSpec

Theseus.Logic.RestoreClient.calculate {m : Memory} {id here there last : String} {y : Addr} {n z i : Int}
  (hx : m.lookup "d9" = Except.ok (Value.loc Logic.Guard.x))
  (lx : m.load (Value.loc Logic.Guard.x) = Except.ok (Value.num n)) (hy : m.lookup id = Except.ok (Value.loc y))
  (ly : m.load (Value.loc y) = Except.ok (Value.num z))
  (hi : m.lookup "d10" = Except.ok (Value.loc Logic.RestoreClient.counter))
  (li : m.load (Value.loc Logic.RestoreClient.counter) = Except.ok (Value.num i)) (sumOK : Logic.Fits (n + z))
  (addOK : Logic.Fits (n + z + i)) (subOK : Logic.Fits (n + z - i)) :
  Logic.Eval Logic.restore (Logic.RestoreClient.answer "+" id here there last) m (Value.num (n + z + i)) m ∧
    Logic.Eval Logic.restore (Logic.RestoreClient.answer "-" id here there last) m (Value.num (n + z - i)) m

Theseus.Logic.restore_client (h : Logic.Guard.AttemptSpec) :
  Logic.VerifiedMain Logic.restore (fun z => z = 79 ∨ z = 83) fun x => False

Theseus.Logic.restore_verified : Logic.VerifiedMain Logic.restore (fun z => z = 79 ∨ z = 83) fun x => False

Theseus.Logic.restore_exactly_once {w : Logic.Word} {o : Outcome}
  (walk : RollbackTrace.Walk Logic.restore Policy.all (initial Logic.restore) w (State.final o)) :
  w = [Logic.Guard.event]
```

## Class representation and clients

```lean
Theseus.Logic.Counter.representation (γ : Iris.GName) (c : Logic.Counter.Site) (n : Int) (d : Nat) (sc : List Scope) :
  have m := c.mem n d sc;
  Logic.world γ m ∗ Logic.Counter.CounterRep γ c n ⊢
    ⌜m.blocks[c.root]? = some (some (Logic.Counter.owner c.id c.value c.gen)) ∧
        m.member (Value.loc (Logic.Counter.addr c.root)) "d1" = Except.ok (Value.loc (Logic.Counter.addr c.value)) ∧
          Logic.HasInt m (Logic.Counter.addr c.value) (Logic.Counter.member c.root c.gen n) n ∧
            m.load (Value.loc (Logic.Counter.addr c.value)) = Except.ok (Value.num n)⌝

Theseus.Logic.Counter.CounterRep.exclusive (γ : Iris.GName) (c : Logic.Counter.Site) (n z : Int) :
  Logic.Counter.CounterRep γ c n ∗ Logic.Counter.CounterRep γ c z ⊢ False

Theseus.Logic.Object.invoke_ref {p : Program} {fn : String} {c : Logic.Object.View} {n z : Int} {d : Nat} {k : Code}
  {sc : List Scope} {i : Info} {γ : Iris.GName} {vs : Stack} {w : Logic.Word} {Φ : Logic.Post}
  (call : Logic.Object.RefCall p fn c n z d) (frame : Logic.Assertion) (ordinary : Logic.Object.Ordinary k)
  (runtime : Logic.Object.Runtime sc) (room : c.slots + d ≤ 2 ^ 31)
  (next :
    Logic.world γ (c.mem z d sc) ∗ c.own γ z ∗ frame ⊢
      Logic.wp p (State.live k (Value.num z :: vs) (c.mem z d sc)) w Φ) :
  Logic.world γ (c.mem n 0 sc) ∗ c.own γ n ∗ frame ⊢
    Logic.wp p (State.live (Instr.invoke i fn [0] :: k) (Value.loc c.loc :: vs) (c.mem n 0 sc)) w Φ

Theseus.Logic.Object.add_method {p : Program} {fn : String} {c : Logic.Object.View} {n y : Int} {d : Nat} {k : Code}
  {sc : List Scope} {i j : Info} {γ : Iris.GName} {vs : Stack} {w : Logic.Word} {Φ : Logic.Post} {R : Logic.Assertion}
  {x r : Int} {left arg : Expr} (spec : Logic.Object.Method p fn c n y (Value.num r)) (fits : Logic.Fits (x + r))
  (ty : i.ty = Ty.int)
  (plan :
    CoreLife.outgoing p
        (State.live (Instr.eval (Expr.binary i "+" left (Expr.call j fn [arg])) :: k) vs (c.mem n d sc)) =
      [State.live (Instr.eval left :: Instr.eval (Expr.call j fn [arg]) :: Instr.binary i "+" false :: k) vs
          (c.mem n d sc),
        State.live (Instr.eval (Expr.call j fn [arg]) :: Instr.eval left :: Instr.binary i "+" true :: k) vs
          (c.mem n d sc)])
  (before : Logic.Eval p left (c.mem n d sc) (Value.num x) (c.mem n d sc))
  (after : Logic.Eval p left (c.mem y (d + 1) sc) (Value.num x) (c.mem y (d + 1) sc))
  (receiver : Logic.Eval p arg (c.mem n d sc) (Value.ptr c.loc) (c.mem n d sc)) (ok : Logic.Object.Ordinary k)
  (runtime : Logic.Object.Runtime sc) (room : c.slots + d < 2 ^ 31)
  (next :
    Logic.world γ (c.mem y (d + 1) sc) ∗ c.own γ y ∗ R ⊢
      Logic.wp p (State.live k (Value.num (x + r) :: vs) (c.mem y (d + 1) sc)) w Φ) :
  Logic.world γ (c.mem n d sc) ∗ c.own γ n ∗ R ⊢
    Logic.wp p (State.live (Instr.eval (Expr.binary i "+" left (Expr.call j fn [arg])) :: k) vs (c.mem n d sc)) w Φ

Theseus.Logic.Counter.ctor_spec : Logic.Counter.CtorSpec

Theseus.Logic.Counter.inc_spec (c : Logic.Counter.Site) : Logic.Counter.IncSpec Logic.counter c.view

Theseus.Logic.Counter.read_spec (c : Logic.Counter.Site) : Logic.Counter.ReadSpec Logic.counter c.view

Theseus.Logic.Counter.advance_client {c : Logic.Object.View} (bump : Logic.Counter.IncSpec Logic.counter c)
  (get : Logic.Counter.ReadSpec Logic.counter c) : Logic.Counter.AdvanceSpec Logic.counter c

Theseus.Logic.Counter.advance_framed (c : Logic.Counter.Site) (n : Int) (lo : Logic.Fits n) (hi : Logic.Fits (n + 2))
  (γ : Iris.GName) (R : Logic.Assertion) (i : Info) (k : Code) (vs : Stack) (sc : List Scope)
  (quiet : Logic.Object.Ordinary k) (runtime : Logic.Object.Runtime sc) (room : c.view.slots + 3 ≤ 2 ^ 31) :
  Logic.Call γ Logic.counter i Logic.Counter.advance [0] (Value.loc c.view.loc :: vs) (c.mem n 0 sc)
    iprop(Logic.Counter.CounterRep γ c n ∗ R) k vs fun e out w =>
    iprop(c.view.post γ (n + 2) 3 sc (Value.num (n + 2)) e out w ∗ R)

Theseus.Logic.Counter.Main.values_after_call (γ : Iris.GName) (n m z : Int) :
  Logic.world γ (Logic.Counter.Main.advanced n m z) ∗
      Logic.Counter.CounterRep γ (Logic.Counter.Main.c n m) z ∗
        Logic.Counter.CounterRep γ (Logic.Counter.Main.other n) m ⊢
    ⌜(Logic.Counter.Main.advanced n m z).load (Value.loc (Logic.Counter.addr (Logic.Counter.Main.c n m).value)) =
          Except.ok (Value.num z) ∧
        (Logic.Counter.Main.advanced n m z).load (Value.loc (Logic.Counter.addr (Logic.Counter.Main.other n).value)) =
          Except.ok (Value.num m)⌝

Theseus.Logic.Counter.Main.close_scope {γ : Iris.GName} {Φ : Logic.Post} {n m z : Int} (r : Int)
  (ret : ⊢ Φ [] (Outcome.normal r)) :
  Logic.world γ (Logic.Counter.Main.doneReading n m z) ∗
      Logic.Counter.CounterRep γ (Logic.Counter.Main.readSite n m z) m ∗
        Logic.Counter.CounterRep γ (Logic.Counter.Main.c n m) z ∗ Logic.point γ (Logic.Counter.Main.y n m) 0 z ⊢
    Logic.wp Logic.counter (State.live Logic.Counter.Main.postRead [Value.num r] (Logic.Counter.Main.doneReading n m z))
      [] Φ

Theseus.Logic.Counter.main_client (make : Logic.Counter.CtorSpec)
  (step : ∀ (c : Logic.Counter.Site), Logic.Counter.AdvanceSpec Logic.counter c.view)
  (get : ∀ (c : Logic.Counter.Site), Logic.Counter.ReadSpec Logic.counter c.view) :
  Logic.VerifiedMain Logic.counter (fun x => x = 42) fun x => False

Theseus.Logic.counter_verified : Logic.VerifiedMain Logic.counter (fun x => x = 42) fun x => False
```

## Tutorial and independent programs

```lean
Theseus.Logic.Tutorial.implementation : Logic.Tutorial.Spec Logic.reference

Theseus.Logic.Tutorial.caller (spec : Logic.Tutorial.Spec Logic.reference) :
  Logic.VerifiedMain Logic.reference (fun x => x = 82) fun x => False

Theseus.Logic.Tutorial.verified : Logic.VerifiedMain Logic.reference (fun x => x = 82) fun x => False

Theseus.Trial.implementation : Trial.Spec

Theseus.Trial.fee_rep (n : Int) (nonnegative : 0 ≤ n) : Logic.Source.Represents Trial.BaseFee n

Theseus.Trial.caller (spec : Trial.Spec) : Logic.VerifiedMain Trial.program (fun x => x = 27) fun x => False

Theseus.Trial.verified : Logic.VerifiedMain Trial.program (fun x => x = 27) fun x => False

Theseus.Trial.witness : OutcomeOf Trial.program (Outcome.normal 27)

Theseus.Trial.exact_result (o : Outcome) : OutcomeOf Trial.program o ↔ o = Outcome.normal 27

Theseus.Trial.Tariff.implementation : Trial.Tariff.Spec

Theseus.Trial.Tariff.credit_rep (n : Int) (valid : 0 ≤ n ∧ n ≤ 20) : Logic.Source.Represents Trial.Tariff.Credit n

Theseus.Trial.Tariff.caller (spec : Trial.Tariff.Spec) :
  Logic.VerifiedMain Trial.Tariff.program (fun x => x = 72) fun x => False

Theseus.Trial.Tariff.verified : Logic.VerifiedMain Trial.Tariff.program (fun x => x = 72) fun x => False

Theseus.Trial.Tariff.witness : OutcomeOf Trial.Tariff.program (Outcome.normal 72)

Theseus.Trial.Tariff.exact_result (o : Outcome) : OutcomeOf Trial.Tariff.program o ↔ o = Outcome.normal 72

Theseus.Trial.Dial.implementation : Trial.Dial.Spec Trial.Dial.program

Theseus.Trial.Dial.pack (n : Int) (lo : 1 ≤ n) (hi : n ≤ 12) : Logic.Source.Represents Trial.Dial.MarkerRep n

Theseus.Trial.Dial.caller (spec : Trial.Dial.Spec Trial.Dial.program) :
  Logic.VerifiedMain Trial.Dial.program (fun x => x = 15) fun x => False

Theseus.Trial.Dial.verified : Logic.VerifiedMain Trial.Dial.program (fun x => x = 15) fun x => False

Theseus.Trial.Dial.only {o : Outcome} (path : OutcomeOf Trial.Dial.program o) : o = Outcome.normal 15

Theseus.Trial.Dial.witness : OutcomeOf Trial.Dial.program (Outcome.normal 15)

Theseus.Trial.Dial.exact_result (o : Outcome) : OutcomeOf Trial.Dial.program o ↔ o = Outcome.normal 15
```

## Witnesses and exact outcome sets

```lean
Theseus.Logic.reference_witness : OutcomeOf Logic.reference (Outcome.normal 82)

Theseus.Logic.bumpMany_witness : OutcomeOf Logic.bumpMany (Outcome.normal 42)

Theseus.Logic.bumpManyPrefix_witness : OutcomeOf Logic.bumpManyPrefix (Outcome.normal 42)

Theseus.Logic.counter_witness : OutcomeOf Logic.counter (Outcome.normal 42)

Theseus.Logic.restore_throw_witness : OutcomeOf Logic.restore (Outcome.normal 79)

Theseus.Logic.restore_return_witness : OutcomeOf Logic.restore (Outcome.normal 83)

Theseus.Logic.reference_exact (o : Outcome) : OutcomeOf Logic.reference o ↔ o = Outcome.normal 82

Theseus.Logic.bumpMany_exact (o : Outcome) : OutcomeOf Logic.bumpMany o ↔ o = Outcome.normal 42

Theseus.Logic.bumpManyPrefix_exact (o : Outcome) : OutcomeOf Logic.bumpManyPrefix o ↔ o = Outcome.normal 42

Theseus.Logic.counter_exact (o : Outcome) : OutcomeOf Logic.counter o ↔ o = Outcome.normal 42

Theseus.Logic.restore_exact (o : Outcome) : OutcomeOf Logic.restore o ↔ o = Outcome.normal 79 ∨ o = Outcome.normal 83

Theseus.Logic.orderFault_normal : OutcomeOf Logic.orderFault (Outcome.normal 42)

Theseus.Logic.orderFault_fault :
  OutcomeOf Logic.orderFault
    (Outcome.fault (Fault.ub "examples/order_fault_right.cpp:8:22: division or remainder by zero"))

Theseus.Logic.orderFault_unsafe (Q : Int → Prop) (T : String → Prop) : ¬Logic.VerifiedMain Logic.orderFault Q T

Theseus.Logic.overflow_same_bump : Logic.overflow.funcs.head? = Logic.reference.funcs.head?

Theseus.Logic.overflow_witness :
  OutcomeOf Logic.overflow (Outcome.fault (Fault.ub "examples/reference.cpp:1:24: signed integer overflow"))

Theseus.Logic.overflow_unsafe (Q : Int → Prop) (T : String → Prop) : ¬Logic.VerifiedMain Logic.overflow Q T
```

## Explicit arbitrary frames in the audit

```lean
Theseus.Logic.bump_with_frame {p : Program} (spec : Logic.BumpSpec p) (γ : Iris.GName) (R : Logic.Assertion) (i : Info)
  (k : Code) (vs : Stack) (m : Memory) (a : Addr) (g : Nat) (n : Int) (fits : Logic.Fits n) (room : n < 2147483647) :
  Logic.Call γ p i (Logic.refName "bump") [0] (Value.loc a :: vs) m iprop(Logic.point γ a g n ∗ R) k vs fun e out w =>
    iprop(Logic.intPost γ a g (n + 1) (fun dst => ∃ b, Logic.HasInt m a b n ∧ dst = Logic.putInt m a b (n + 1)) e out
          w ∗
        R)

Theseus.Logic.loop_with_frame {p : Program} (spec : Logic.ManySpec p) (γ : Iris.GName) (R : Logic.Assertion) (i : Info)
  (order : List Nat) (args : Stack) (k : Code) (vs : Stack) (m : Memory) (a : Addr) (g : Nat) (n count : Int)
  (argsOK : gather order args = ([Value.loc a, Value.num count], vs)) (shape : Logic.Canonical m a n)
  (space : m.blocks.size < 2 ^ 31) (fits : Logic.Fits n) (lo : 0 ≤ count) (hi : count ≤ 2147483647)
  (total : Logic.Fits (n + count)) :
  Logic.Call γ p i (Logic.countedName "bump_many") order args m iprop(Logic.point γ a g n ∗ R) k vs fun e out w =>
    iprop(Logic.intPost γ a g (n + count) (fun dst => ∃ b, Logic.HasInt m a b n ∧ dst = Logic.manyOut m a b (n + count))
          e out w ∗
        R)

Theseus.Logic.attempt_with_frame (γ : Iris.GName) (R : Logic.Assertion) (i : Info) (order : List Nat) (args : Stack)
  (k : Code) (vs : Stack) (c : Logic.Guard.Caller) (n a b : Int)
  (argsOK : gather order args = ([Value.loc Logic.Guard.x, Value.num a, Value.num b], vs))
  (safe : escapesCleanup Logic.Guard.ex k = false) (fits : Logic.Fits n) (room : n < 2147483647) (ha : Logic.Fits a)
  (hb : Logic.Fits b) :
  Logic.Call γ Logic.restore i Logic.Guard.fn order args (c.mem n) iprop(Logic.point γ Logic.Guard.x c.generation n ∗ R)
    k vs fun e out w => iprop(Logic.Guard.attemptPost γ c n a b e out w ∗ R)
```
