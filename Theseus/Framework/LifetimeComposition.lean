import Theseus.Framework.Activation
import Theseus.Framework.Boundary
import Theseus.Framework.FailedScope
import Theseus.Framework.Renewal
import Theseus.Logic.SegmentCut

/-! Open lifetime cuts. The endpoints carry the suspended control and exit,
    including the physical store used by the world interpretation. Cleanup
    below uses only actual machine segments and the machine's action lists. -/
noncomputable section
namespace Theseus.Framework.LifetimeComposition
open Logic RollbackTrace Failure Iris Iris.BI
local bi (IProp CppGF)

structure Port where
  code : Code
  stack : Stack
  exit : Exit
  mem : Memory

def Port.state (i : Port) := resume i.code i.stack i.exit i.mem

/-- The outside scope suffix includes names, pending actions and ownership.
    Protected blocks are compared in full, including phase and generation. -/
structure Outside where
  protects : Nat → Prop
  scopes : List Scope

structure Retained (o : Outside) (m out : Memory) : Prop where
  before : o.scopes <:+ m.scopes
  after : o.scopes <:+ out.scopes
  slots : ∀ j, o.protects j → out.blocks[j]? = m.blocks[j]?

structure Fragment (γ : GName) (p : Program) (o : Outside) (i j : Port)
    (P Q : Assertion) (w : Word) : Prop where
  path : Segment p i.state j.state w
  keep : Retained o i.mem j.mem
  act : Action γ p i.state i.mem P j.code j.stack j.exit j.mem w Q

variable {γ : GName} {p : Program} {o : Outside} {i j l : Port} {P Q R : Assertion}
  {s t : State} {m mid out : Memory} {u v w : Word} {k rest : Code} {vs : Stack}
  {ex : ExceptionObject} {a : Addr} {b : Block} {d : String}
  {x : Ticket} {xs ys lost : List Ticket}

theorem Retained.thenKeep (h : Retained o m mid) (g : Retained o mid out) :
    Retained o m out :=
  ⟨h.before,g.after,fun n hn => (g.slots n hn).trans (h.slots n hn)⟩

theorem Retained.eligible (h : Retained o m out) (slot : o.protects x.addr.block)
    (ready : x.Eligible m) : x.Eligible out := by
  obtain ⟨c,present,props⟩ := ready
  exact ⟨c,(h.slots _ slot).trans present,props⟩

theorem Fragment.lift (path : Segment p i.state j.state w) (keep : Retained o i.mem j.mem)
    (change : world γ i.mem ∗ P ⊢ |==> (world γ j.mem ∗ Q)) :
    Fragment γ p o i j P Q w :=
  ⟨path,keep,Action.lift path change⟩

theorem Fragment.bind (first : Fragment γ p o i j P Q u)
    (next : Fragment γ p o j l Q R v) : Fragment γ p o i l P R (u ++ v) :=
  ⟨first.path.trans next.path,first.keep.thenKeep next.keep,first.act.bind next.act⟩

theorem Fragment.frame (h : Fragment γ p o i j P Q w) (F : Assertion) :
    Fragment γ p o i j iprop(P ∗ F) iprop(Q ∗ F) w :=
  ⟨h.path,h.keep,h.act.frame F⟩

/-- Resume the exact suspended activation under any caller continuation.
    The second proof may depend on the retained physical support. -/
theorem Fragment.continue {post : Ensures} (h : Fragment γ p o i j P Q w)
    (next : Retained o i.mem j.mem →
      Triple γ p j.state j.mem Q k vs (Activation.prepended w post)) :
    Triple γ p i.state i.mem P k vs post :=
  Activation.thenAct h.act (next h.keep)

/-- Typed tickets use their own heap update. A scalar world update alone
    cannot certify a change to a live record or an indexed slot. -/
theorem Fragment.indexed {pre : Assertion} {post : Ensures}
    (h : Fragment γ p o i j P Q w)
    (step : Indexed.heap γ i.mem ∗ pre ⊢ |==>
      (Indexed.heap γ j.mem ∗ post j.exit j.mem w)) :
    Indexed.Rule γ p i.state i.mem pre j.code j.stack post :=
  Indexed.Rule.lift h.path step

/-- Progress supplies a real path to each certified cut. Segment.next,
    independently, requires all admissible successors. -/
theorem progress (path : Segment p s t w) : Walk p .all s w t := by
  induction path with
  | refl => exact .refl
  | next obs _ ih =>
    obtain ⟨y,st⟩ := live_progress p _ _ _
    rw [← obs y st]
    exact .cons st (ih y st)

theorem Fragment.cover (h : Fragment γ p o i j P Q w) (run : Walk p .all i.state v t) :
    (∃ tail, w = v ++ tail ∧ Segment p t j.state tail) ∨
    (Walk p .all i.state w j.state ∧ ∃ tail, v = w ++ tail ∧ Walk p .all j.state tail t) :=
  h.path.prefix run

/-- Use the same cleanup rule for fallthrough, value, return and exception.
    Any pending outer work remains in the caller's code and scope suffix. -/
theorem scope {actions : List (String × Value)} {e : Exit}
    (order : m.actions = actions) (body : Drain p actions m out w)
    (keep : Retained o m out.leave) (change : world γ m ∗ P ⊢ |==> (world γ out.leave ∗ Q)) :
    Fragment γ p o ⟨.leave :: k,vs,e,m⟩ ⟨k,vs,e,out.leave⟩ P Q w :=
  Fragment.lift (body.scope order) keep change

/-- Terminal boundaries discharge only the terminal post. They do not
    imply any additional call, permission update or storage release. -/
theorem stopped {hist : Word} {post : Post}
    (h : Fragment γ p o i ⟨.barrier :: k,vs,.raised ex,out⟩ P Q w)
    (allowed : world γ out ∗ Q ⊢ post (hist ++ w) (.terminated Boundary.reason)) :
    world γ i.mem ∗ P ⊢ wp p i.state hist post :=
  h.act.use (Boundary.boundaryWP allowed)

/-- Ended members still have allocated storage. This predicate excludes
    both a live replacement and a released tombstone. -/
def Ended (m : Memory) (x : Ticket) : Prop :=
  ∃ b, m.blocks[x.addr.block]? = some (some b) ∧ b.storage = .member ∧
    b.phase = .ended ∧ b.generation = x.generation ∧ b.destructor = none

private theorem Ended.ineligible {y : Ticket} (h : Ended m x) (same : x.addr.block = y.addr.block) :
    ¬ y.Eligible m := by
  obtain ⟨_,here,_,ended,_⟩ := h
  rintro ⟨_,there,_,live,_⟩
  rw [← same,here] at there
  cases there
  rw [live] at ended
  contradiction

/-- The suffix is already on the actual stack when the body begins.
    Only its head request is consumed. A call must return normally on
    this domain, even when it has no nonthrowing annotation. -/
structure Leaf (p : Program) (x : Ticket) (m out : Memory) : Prop where
  eligible : x.Eligible m
  cut : ∀ k vs, ∃ (f : Definition p) (b : Block) (mid : Memory),
    f.key = x.dtor ∧ m.blocks[x.addr.block]? = some (some b) ∧
    let running := destroying m x.addr b
    let code := Instr.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
      (.drop :: .destroyMembers (.loc x.addr) :: barrier f.fn.nonThrowing k)
    running.blocks[x.addr.block]? = some (some {b with phase := .destroying}) ∧
    Step p .all (.live (x.instr :: k) vs m) (.live code vs running) ∧
    Segment p (.live (x.instr :: k) vs m) (.live code vs running) [.entered x] ∧
    Exec p f.fn.body running mid ∧ mid.actions = [] ∧
    mid.leave.memberActions (.loc x.addr) = [] ∧
    out = mid.leave.finishDestruction (.loc x.addr) ∧
    To p (.live code vs running) (.live k vs out)
  ended : Ended out x

theorem Leaf.dispose (h : Leaf p x m out) :
    Dispose p x.dtor (.loc x.addr) m out [.entered x] := by
  intro k vs
  obtain ⟨_,_,_,_,_,_,_,entry,_,_,_,_,tail⟩ := h.cut k vs
  exact entry.trans tail

private theorem residual {code : Code} {start : Memory}
    (full : Segment p (.live (x.instr :: k) vs m) (.live k vs out) [.entered x])
    (step : Step p .all (.live (x.instr :: k) vs m) (.live code vs start))
    (seen : observe (.live (x.instr :: k) vs m) (.live code vs start) = [.entered x]) :
    To p (.live code vs start) (.live k vs out) := by
  generalize eq : [Event.entered x] = word at full
  cases full with
  | next obs run =>
    have head := (obs _ step).symm.trans seen
    rw [head] at eq
    simp only [List.cons_append,List.nil_append,List.cons.injEq,_root_.true_and] at eq
    unfold To
    rw [eq]
    exact run _ step

theorem Leaf.explicit {g : Nat} (f : Definition p)
    (present : m.blocks[a.block]? = some (some b))
    (storage : b.storage = .member) (nz : a.block ≠ 0)
    (live : b.phase = .live) (generation : b.generation = g)
    (registered : b.destructor = some f.key)
    (named : f.key.isEmpty = false) (notMain : f.key != "main")
    (launch : ∀ k vs, autoDestroy p f.key (.loc a) k vs m =
      .live (.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
        (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k)) vs (destroying m a b))
    (body : Exec p f.fn.body (destroying m a b) mid)
    (quiet : mid.actions = []) (leaf : mid.leave.memberActions (.loc a) = [])
    (unchanged : mid.leave.blocks[a.block]? = some (some {b with phase := .destroying})) :
    Leaf p ⟨a,g,f.key⟩ m (mid.leave.finishDestruction (.loc a)) := by
  subst g
  refine ⟨⟨b,present,storage,live,rfl,registered,named,nz⟩,?_,?_⟩
  · intro k vs
    have still : (destroying m a b).blocks[a.block]? =
        some (some {b with phase := .destroying}) := by
      have lt := (Array.getElem?_eq_some_iff.mp present).choose
      simp [destroying, Array.getElem?_push,lt,Nat.ne_of_lt lt]
    refine ⟨f,b,mid,rfl,present,still,
      CoreLife.mem_outgoing.mp (List.mem_singleton.mpr (launch k vs).symm),
      Segment.enterDestructor present live named (launch k vs) still rfl,
      body,quiet,leaf,rfl,?_⟩
    have all := Dispose.explicit f present live named notMain launch body quiet .nil leaf k vs
    refine residual (x := ⟨a,b.generation,f.key⟩) all ?_ ?_
    · apply CoreLife.mem_outgoing.mp
      exact List.mem_singleton.mpr (launch k vs).symm
    · simp [Ticket.instr,observe,present,still,live,named]
      exact ⟨rfl,rfl⟩
  · have finish := Memory.finish_member_spec unchanged storage nz .uninit
    exact ⟨_,finish.2.1,storage,rfl,rfl,rfl⟩

/-- The unentered suffix retains its own blocks through the current call.
    The later calls leave the ended block in place until parent teardown. -/
inductive Sweep (p : Program) : List Ticket → Memory → Memory → Prop where
  | nil {m : Memory} : Sweep p [] m m
  | cons {x : Ticket} {m mid out : Memory} {xs : List Ticket} (head : Leaf p x m mid)
      (waiting : ∀ y ∈ xs, mid.blocks[y.addr.block]? = m.blocks[y.addr.block]?)
      (tail : Sweep p xs mid out)
      (finished : out.blocks[x.addr.block]? = mid.blocks[x.addr.block]?) :
      Sweep p (x :: xs) m out

theorem Sweep.retire (h : Sweep p xs m out) : Retire p xs m out := by
  induction h with
  | nil => exact .nil
  | cons head _ _ _ ih => exact .cons head.dispose ih

theorem Sweep.ready (h : Sweep p xs m out) : Ready m xs := by
  induction h with
  | nil => exact fun _ mem => by cases mem
  | cons head waiting _ _ ih =>
    intro y mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact head.eligible
    obtain ⟨c,present,props⟩ := ih y mem
    exact ⟨c,(waiting y mem).symm.trans present,props⟩

theorem Sweep.once (h : Sweep p xs m out) :
    (xs.map (·.addr.block)).Nodup ∧ ∀ y ∈ xs, Ended out y := by
  induction h with
  | nil => exact ⟨.nil,fun _ mem => by cases mem⟩
  | cons head _ tail finished ih =>
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
    · intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      exact head.ended.ineligible eq.symm (tail.ready y hy)
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|mem
      · obtain ⟨c,present,props⟩ := head.ended
        exact ⟨c,finished.trans present,props⟩
      exact ih.2 y mem

/-- The active cut has one fewer *unentered* request. Suffix descent
    starts only at the endpoint of the complete nonescaping call. -/
theorem Sweep.active (h : Sweep p (x :: xs) m out) :
    ∃ mid, Leaf p x m mid ∧ Ready mid xs ∧ Sweep p xs mid out ∧
      x.addr.block ∉ xs.map (·.addr.block) ∧
      ∀ k vs, Segment p (.live (x.instr :: (xs.map Ticket.instr ++ k)) vs m)
        (.live (xs.map Ticket.instr ++ k) vs mid) [.entered x] ∧
        Segment p (.live (xs.map Ticket.instr ++ k) vs mid) (.live k vs out)
          (xs.map Event.entered) := by
  have sep := (List.nodup_cons.mp h.once.1).1
  cases h with
  | cons head _ tail _ =>
    refine ⟨_,head,tail.ready,tail,sep,fun k vs => ⟨head.dispose _ _,?_⟩⟩
    simpa [job,show Ticket.instr = fun x => Instr.destroy x.dtor (.loc x.addr) from rfl,Function.comp_def] using tail.retire.drain.run (k := k) (vs := vs)

/-- Enumerate untouched owned destinations from the actual parent, not
    destructor names. Distinct fields may select the same destructor. -/
def dormant (m : Memory) (b : Block) : List Addr :=
  b.fields.filterMap fun f => do
    guard (!f.isRef)
    let a ← f.binding
    let some slot ← m.blocks[a.block]? | none
    guard (slot.phase == .reserved)
    return a

/-- A local catch path has no silent escape across a barrier. Every
    intervening leave checks the real scan. Every register consumes
    exactly its own reverse completed prefix before moving outwards. -/
inductive Ordered (p : Program) (ex : ExceptionObject) :
    State → List Ticket → List Ticket → List Addr → State → Prop where
  | stop {k : Code} {vs : Stack} {m : Memory} :
      Ordered p ex (.live (.propagate ex :: k) vs m) [] [] [] (.live (.propagate ex :: k) vs m)
  | leave {k rest : Code} {m : Memory} {vs : Stack} {xs lost : List Ticket}
      {idle : List Addr} {t : State}
      (scan : nextUnwind ex k = .cleanup [.leave] rest) (quiet : m.actions = [])
      (next : Ordered p ex (.live (.propagate ex :: rest) vs m.leave) xs lost idle t) :
      Ordered p ex (.live (.propagate ex :: k) vs m) xs lost idle t
  | abort {m mid : Memory} {a : Addr} {b : Block} {xs ys lost : List Ticket}
      {k : Code} {vs : Stack} {d : String} {idle : List Addr} {t : State}
      (broken : Aborted m a b xs) (nz : a.block ≠ 0)
      (calls : Sweep p xs m mid)
      (root : mid.blocks[a.block]? = some (some b))
      (next : Ordered p ex (.live (.propagate ex :: k) vs (mid.finishDestruction (.loc a)))
        ys lost idle t) :
      Ordered p ex (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m)
        (xs ++ ys) (⟨a,b.generation,d⟩ :: lost) (dormant m b ++ idle) t

variable {idle : List Addr} {dest : State}

theorem Ordered.join {more : List Ticket} {waiting : List Addr}
    (left : Ordered p ex s xs lost idle t) (right : Ordered p ex t ys more waiting dest) :
    Ordered p ex s (xs ++ ys) (lost ++ more) (idle ++ waiting) dest := by
  induction left with
  | stop => exact right
  | leave scan quiet _ ih => exact .leave scan quiet (ih right)
  | abort broken nz calls root _ ih =>
    rw [List.append_assoc,List.cons_append,List.append_assoc]
    exact .abort broken nz calls root (ih right)

theorem Ordered.realize (h : Ordered p ex s xs lost idle t) :
    Segment p s t (xs.map Event.entered) ∧ Cuts p s lost := by
  induction h with
  | stop => exact ⟨.refl,fun _ mem => by cases mem⟩
  | @leave _ _ _ vs _ _ _ _ scan quiet _ ih =>
    have prior := Arguments.propagate (p := p) (vs := vs) scan quiet
    exact ⟨prior.trans ih.1,ih.2.pre prior⟩
  | @abort _ _ _ _ _ _ _ k vs d _ _ broken _ calls _ _ ih =>
    have prior := broken.resume (p := p) (ex := ex) (d := d) (k := k) (vs := vs) calls.retire
    rw [List.map_append]
    refine ⟨prior.trans ih.1,?_⟩
    intro r mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,_,_,_,_,_,_,.refl,broken,rfl,broken.excluded⟩
    exact ih.2.pre prior _ mem

/-- At the end of any layer the failed receiver either remains allocated
    as an ended member, or has a complete-object tombstone. This cut is
    earlier than the handler and does not conflate the two lifetimes. -/
theorem Ordered.retirement (h : Ordered p ex s xs lost idle t) (mem : x ∈ lost) :
    ∃ w k vs mid, Segment p s (.live (.propagate ex :: k) vs mid) w ∧
      (Ended mid x ∨ mid.blocks[x.addr.block]? = some none) := by
  induction h with
  | stop => cases mem
  | leave scan quiet _ ih =>
    obtain ⟨_,_,_,_,path,done⟩ := ih mem
    exact ⟨_,_,_,_,(Arguments.propagate scan quiet).trans path,done⟩
  | @abort m mid a b xs ys lost k vs d idle t broken nz calls root _ ih =>
    have prior := broken.resume (ex := ex) (k := k) (vs := vs) (d := d) calls.retire
    rcases List.mem_cons.mp mem with rfl|mem
    · refine ⟨_,_,_,_,prior,?_⟩
      by_cases storage : b.storage = .member
      · exact .inl ⟨_,(Memory.finish_member_spec root storage nz .uninit).2.1,storage,rfl,rfl,rfl⟩
      exact .inr (Memory.finish_owner_released root storage nz).1
    obtain ⟨_,_,_,_,path,done⟩ := ih mem
    exact ⟨_,_,_,_,prior.trans path,done⟩

/-- Construction and propagation join at the very same throw state.
    Fresh adoptions are observed in construction order. The exceptional
    continuation takes both fresh and preexisting registrations. -/
abbrev Result := List Ticket → List Ticket → List Addr → ExceptionObject → State → Prop

def Acquire (p : Program) (s : State) (pending : List Ticket) (post : Result) : Prop :=
  ∃ fresh lost idle ex k vs m t,
    Segment p s (.live (.propagate ex :: k) vs m) (fresh.reverse.map Event.adopted) ∧
    Ordered p ex (.live (.propagate ex :: k) vs m) (fresh ++ pending) lost idle t ∧
    post (fresh ++ pending) lost idle ex t

def Release (p : Program) (ex : ExceptionObject) (s : State) (pending : List Ticket)
    (post : List Ticket → List Addr → State → Prop) : Prop :=
  ∃ lost idle t, Ordered p ex s pending lost idle t ∧ post lost idle t

variable {post : Result} {after : List Ticket → List Addr → State → Prop}

theorem Acquire.step (prior : To p s t) (next : Acquire p t xs post) : Acquire p s xs post := by
  obtain ⟨_,_,_,_,_,_,_,_,head,tail⟩ := next
  exact ⟨_,_,_,_,_,_,_,_,prior.trans head,tail⟩

theorem Acquire.adopt (publish : Segment p s t [.adopted x])
    (next : Acquire p t (x :: xs) post) : Acquire p s xs post := by
  obtain ⟨fresh,lost,idle,ex,k,vs,m,dest,head,work,done⟩ := next
  refine ⟨fresh ++ [x],lost,idle,ex,k,vs,m,dest,?_,?_,?_⟩
  · simpa using publish.trans head
  · simpa using work
  · simpa using done

theorem Acquire.fail (prior : To p s (.live (.propagate ex :: k) vs m))
    (release : Release p ex (.live (.propagate ex :: k) vs m) xs
      (fun lost idle => post xs lost idle ex)) : Acquire p s xs post := by
  obtain ⟨_,_,_,tail⟩ := release
  exact ⟨[],_,_,_,_,_,_,_,prior,tail⟩

theorem Release.leave (scan : nextUnwind ex k = .cleanup [.leave] rest)
    (quiet : m.actions = [])
    (next : Release p ex (.live (.propagate ex :: rest) vs m.leave) xs after) :
    Release p ex (.live (.propagate ex :: k) vs m) xs after := by
  obtain ⟨_,_,_,work,done⟩ := next
  exact ⟨_,_,_,.leave scan quiet work,done⟩

theorem Release.abort {all : List Ticket} (broken : Aborted m a b xs)
    (nz : a.block ≠ 0) (debt : all = xs ++ ys) (calls : Sweep p xs m mid)
    (root : mid.blocks[a.block]? = some (some b))
    (next : Release p ex (.live (.propagate ex :: k) vs (mid.finishDestruction (.loc a))) ys
      (fun lost idle => after (⟨a,b.generation,d⟩ :: lost) (dormant m b ++ idle))) :
    Release p ex (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m) all after := by
  subst all
  obtain ⟨_,_,_,work,done⟩ := next
  exact ⟨_,_,_,.abort broken nz calls root work,done⟩

theorem Release.ready (done : after [] [] (.live (.propagate ex :: k) vs m)) :
    Release p ex (.live (.propagate ex :: k) vs m) [] after :=
  ⟨[],[],_,.stop,done⟩

/-- Borrow one scalar. The cleanup may update this block only. Its own
    generation, the remaining earlier allocations and outer scopes survive. -/
def outside (m : Memory) (a : Addr) : Outside :=
  ⟨fun j => j < m.blocks.size ∧ a.block ≠ j,m.scopes.tail⟩

variable {goal : Expect} {payload : Int} {g : Nat} {expected : List Addr}

/-- At the live handler even an earlier ended member has been released
    by its enclosing owner. Include the unstarted suffix in the check. -/
def Released (out : Memory) (xs lost : List Ticket) (idle : List Addr) :=
  ∀ a ∈ (xs ++ lost).map Ticket.addr ++ idle, out.blocks[a.block]? = some none

def Caught (p : Program) (goal : Expect) (payload : Int) (expected : List Addr)
    (m : Memory) (a : Addr) (g : Nat) : Result :=
  fun xs lost idle ex t =>
    Inventory p goal xs lost ∧ idle = expected ∧
    ((xs ++ lost).map (·.addr.block) ++ idle.map Addr.block).Nodup ∧
    ∃ loc id body saved k vs out b,
      ex = ⟨.int,loc⟩ ∧
      t = resume (.handler [(some ⟨id,.int,false⟩,body)] saved :: k) vs (.raised ex) out ∧
      out.load loc = .ok (.num payload) ∧
      HasInt out a b goal.restored ∧ b.generation = g ∧ Reclaimed m out ex ∧
      Retained (outside m a) m out ∧ Released out xs lost idle ∧
      ∀ c, HasInt out a c goal.restored → Boundary.Returned p t goal.answer

theorem Retained.preserves (h : Retained (outside m a) m out) (runtime : out.constantFloor = none) :
    Preserves m out a :=
  fun j _ _ ne live => live.transport (h.slots j ⟨live.bound,ne⟩) runtime

private theorem Caught.handler (h : Caught p goal payload expected m a g xs lost idle ex t) :
    Handler p goal m a g xs lost t := by
  obtain ⟨order,_,_,_,_,_,_,_,_,_,_,_,here,_,live,gen,gone,keep,_,tail⟩ := h
  exact ⟨order,_,_,_,_,_,_,_,here,live,gen,gone,keep.preserves live.runtime,
    fun c hc => (tail c hc).finish⟩

/-- The checked local proof retains its stronger ordered witness while
    also exporting the full original Failure.Verified judgment. -/
def Begin (p : Program) (s : State) (goal : Expect) (payload : Int) (expected : List Addr) : Prop :=
  ∃ i ctor arg id target k vs m a b n,
    let start := State.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m
    To p s start ∧ m.lookup id = .ok (.loc a) ∧ HasInt m a b n ∧
      Acquire p start [] (Caught p goal payload expected m a b.generation)

theorem Begin.step (path : To p s t) (next : Begin p t goal payload expected) :
    Begin p s goal payload expected := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,head,rest⟩ := next
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,path.trans head,rest⟩

theorem Begin.borrow {i arg : Info} {ctor id : String} {target : Param} {n : Int}
    (reference : m.lookup id = .ok (.loc a)) (live : HasInt m a b n)
    (proof : Acquire p (.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m)
      [] (Caught p goal payload expected m a b.generation)) :
    Begin p (.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m)
      goal payload expected :=
  ⟨_,_,_,_,_,_,_,_,_,_,_,.refl,reference,live,proof⟩

def Certified (p : Program) (goal : Expect) (payload : Int) (expected : List Addr) :=
  ∃ body, initial p = .live [.exec body,.endCall "main" .int] [] {} ∧
    Begin p (.live [.exec body,.endCall "main" .int] [] {}) goal payload expected

theorem Certified.verified (h : Certified p goal payload expected) : Verified p goal := by
  obtain ⟨_,main,_,_,_,_,_,_,_,_,_,_,_,head,reference,live,
    fresh,lost,_,_,_,_,_,dest,introPath,order,caught⟩ := h
  refine Failure.beginMain main (Failure.Begin.step head (Failure.Begin.borrow reference live ?_))
  exact ⟨fresh,lost,dest,introPath.trans order.realize.1,
    order.realize.2.pre introPath,caught.handler⟩

/-- A single shared throw point, ordered evidence and live handler cut.
    In particular, the logical frame may contain an unrelated active
    owner, and the continuation may read the borrowed point again. -/
theorem Certified.cut (h : Certified p goal payload expected) :
    ∃ code vs m a b n xs lost ex failure saved id body k stack out,
      To p (initial p) (.live code vs m) ∧ HasInt m a b n ∧
      Segment p (.live code vs m) failure (xs.reverse.map Event.adopted) ∧
      let arrival := resume (.handler [(some ⟨id,.int,false⟩,body)] saved :: k) stack (.raised ex) out
      Ordered p ex failure xs lost expected arrival ∧ Inventory p goal xs lost ∧
      ((xs ++ lost).map (·.addr.block) ++ expected.map Addr.block).Nodup ∧
      Reclaimed m out ex ∧ Released out xs lost expected ∧ Boundary.At p payload arrival (.caught goal.answer) ∧
      ∀ γ F, Fragment γ p (outside m a) ⟨code,vs,.fall,m⟩
        ⟨.handler [(some ⟨id,.int,false⟩,body)] saved :: k,stack,.raised ex,out⟩
        iprop(point γ a b.generation n ∗ F) iprop(point γ a b.generation goal.restored ∗ F)
        (word xs) := by
  obtain ⟨_,entry,_,_,_,_,_,_,_,m,a,b,n,head,_,live,
    fresh,lost,idle,ex,_,_,_,dest,initialPath,order,info⟩ := h
  rw [List.append_nil] at order info
  obtain ⟨labels,rfl,sep,loc,id,body,saved,k,stack,out,c,rfl,rfl,
    payloadOK,restored,gen,gone,keep,freed,tail⟩ := info
  rw [entry]
  refine ⟨_,_,m,a,b,n,fresh,lost,_,_,saved,id,body,k,stack,out,
    head,live,initialPath,order,labels,sep,gone,freed,.handled payloadOK (tail c restored),?_⟩
  intro γ F
  apply Fragment.frame
  apply Fragment.lift (initialPath.trans order.realize.1) keep
  rw [← gen]
  exact change_point restored (keep.preserves restored.runtime)

/-- Strengthen the terminal word to identify the missing receivers by
    address. The unstarted member can have the very same destructor as
    a completed sibling, so a test on names would be insufficient. -/
theorem Certified.complete {result : Outcome} (h : Certified p goal payload expected)
    (run : Walk p .all (initial p) w (.final result)) :
    ∃ xs lost, Inventory p goal xs lost ∧ w = word xs ∧ result = .normal goal.answer ∧
      (xs.map (·.addr.block)).Nodup ∧
      ∀ x, x.addr.block ∈ lost.map (·.addr.block) ++ expected.map Addr.block →
        Event.entered x ∉ w ∧ Event.adopted x ∉ w := by
  obtain ⟨_,_,_,_,_,_,xs,lost,_,_,_,_,_,_,_,_,head,_,_,_,labels,sep,_,_,atCut,framed⟩ := h.cut
  have first := head.trans (framed 0 iprop(True)).path
  obtain ⟨_,rest,split,last⟩ := first.factor run
  cases atCut with
  | handled _ tail =>
    obtain ⟨_,suffix,eq,last⟩ := tail.finish.factor last
    cases last
    case cons bad _ => cases bad
    simp only [List.append_nil] at eq
    subst rest
    rw [List.append_nil] at split
    subst w
    rw [List.map_append,List.append_assoc] at sep
    have distinct := List.nodup_append.mp sep
    refine ⟨xs,lost,labels,rfl,rfl,distinct.1,?_⟩
    intro x skipped
    have absent : x ∉ xs :=
      fun hit => distinct.2.2 _ (List.mem_map_of_mem hit) _ skipped rfl
    simp [word,absent]

private theorem Ordered.noFailure (h : Ordered p ex s xs [] idle t) :
    xs = [] ∧ idle = [] ∧ To p s t := by
  generalize eq : ([] : List Ticket) = gone at h
  induction h with
  | stop => exact ⟨rfl,rfl,.refl⟩
  | leave scan quiet _ ih =>
    obtain ⟨rfl,rfl,step⟩ := ih eq
    exact ⟨rfl,rfl,(Arguments.propagate scan quiet).trans step⟩
  | abort => contradiction

/-- Invert a single failed registration at the real cut, including the
    selected stack, remaining parent work and suffix after endObject. -/
theorem Ordered.single (h : Ordered p ex s xs [x] idle t) :
    ∃ k vs m b mid,
      To p s (.live (.propagate ex :: .drop :: .register x.dtor (.loc x.addr) :: k) vs m) ∧
      Aborted m x.addr b xs ∧ b.generation = x.generation ∧ dormant m b = idle ∧
      To p s (.live (xs.map Ticket.instr ++ .endObject (.loc x.addr) :: .propagate ex :: k) vs m) ∧
      Sweep p xs m mid ∧ mid.blocks[x.addr.block]? = some (some b) ∧
      To p (.live (.endObject (.loc x.addr) :: .propagate ex :: k) vs mid) t := by
  generalize eq : [x] = gone at h
  induction h with
  | stop => contradiction
  | leave scan quiet _ ih =>
    obtain ⟨_,_,_,_,_,reg,broken,gen,unused,head,calls,root,last⟩ := ih eq
    exact ⟨_,_,_,_,_,(Arguments.propagate scan quiet).trans reg,broken,gen,unused,
      (Arguments.propagate scan quiet).trans head,calls,root,last⟩
  | @abort m mid a b xs ys lost k vs d idle t broken _ calls root next _ =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    obtain ⟨rfl,rfl,finish⟩ := next.noFailure
    rw [List.append_nil,List.append_nil]
    refine ⟨k,vs,m,b,mid,.refl,broken,rfl,rfl,?_,calls,root,To.step rfl rfl finish⟩
    refine To.step (u := .live (.destroyMembers (.loc a) :: .propagate ex :: k) vs m) rfl rfl ?_
    refine Segment.one ?_ rfl
    change [State.live (memberCode (.loc a) m ++ .propagate ex :: k) vs m] = _
    rw [memberCode,broken.actions,List.map_map,List.append_assoc]
    rfl

/-- Split at an actual pending instruction, not a rescan of the lexical
    scope. The first fragment can leave outer owners for the second one.
    The physical expiry is paid only by the final fragment. -/
def waiting (ys : List (String × Value)) (k : Code) (vs : Stack) (e : Exit) (m : Memory) : Port :=
  match e with
  | .fall => ⟨pendingCode ys k,vs,.fall,m⟩
  | .value v => ⟨pendingCode ys k,v :: vs,.fall,m⟩
  | .ret v => ⟨pendingCode ys (.jump .ret :: k),v :: vs,.fall,m⟩
  | .raised ex => ⟨pendingCode ys (.propagate ex :: k),vs,.fall,m⟩

theorem partialScope {early late : List (String × Value)} {e : Exit}
    (order : m.actions = early ++ late) (first : Drain p early m mid u)
    (keep : Retained o m mid) (change : world γ m ∗ P ⊢ |==> (world γ mid ∗ Q)) :
    Fragment γ p o ⟨.leave :: k,vs,e,m⟩ (waiting late k vs e mid) P Q u := by
  cases e with
  | fall | value => exact Fragment.lift (first.until order) keep change
  | ret => exact Fragment.lift (first.untilJump order rfl) keep change
  | raised => exact Fragment.lift (first.untilRaise order rfl) keep change

private theorem expire {late : List (String × Value)} {e : Exit}
    (last : Drain p late mid out v) (keep : Retained o mid out.leave)
    (change : world γ mid ∗ Q ⊢ |==> (world γ out.leave ∗ R)) :
    Fragment γ p o (waiting late k vs e mid) ⟨k,vs,e,out.leave⟩ Q R v := by
  have path (code : Code) (stack : Stack) :
      Segment p (.live (pendingCode late code) stack mid) (.live code stack out.leave) v := by
    simpa [pendingCode] using (last.run (k := .expire :: code) (vs := stack)).trans
      (Segment.one (t := .live code stack out.leave) rfl (show _ = [] from rfl))
  cases e <;> exact Fragment.lift (path _ _) keep change

theorem splitScope {early late : List (String × Value)} {e : Exit}
    (order : m.actions = early ++ late) (first : Drain p early m mid u)
    (last : Drain p late mid out v)
    (keep : Retained o m mid) (kept : Retained o mid out.leave)
    (one : world γ m ∗ P ⊢ |==> (world γ mid ∗ Q))
    (two : world γ mid ∗ Q ⊢ |==> (world γ out.leave ∗ R)) :
    Fragment γ p o ⟨.leave :: k,vs,e,m⟩ ⟨k,vs,e,out.leave⟩ P R (u ++ v) :=
  (partialScope order first keep one).bind (expire last kept two)

/-- The only normal publication supported by this scalar rule is the
    selected renewal. Fresh permissions are checked at its new generation. -/
theorem renewal {fn : Definition p} {site : PlacementSite fn} {id : String} {z : Value}
    (old : Memory.IntSlot m id a b) (binding : m.lookup site.name = .ok (.loc a))
    (reserve : m.changeScalar id .reuse = .ok (mid,a))
    (init : Renewal.Initializes p mid site.arg z) (publish : mid.initScalar a z = .ok out)
    (change : world γ m ∗ P ⊢ |==> (world γ out ∗ Q)) :
    Fragment γ p (outside m a) ⟨.eval site.expression :: k,vs,.fall,m⟩
      ⟨k,vs,.value (.ptr a),out⟩ P Q [] ∧ Renewal.Published m out id a b.generation z := by
  have fresh := Renewal.published old reserve publish init
  refine ⟨Fragment.lift (Renewal.evaluate binding reserve init publish k vs) ?_ change,fresh⟩
  refine ⟨List.tail_suffix _,?_,fun j h => fresh.frame.other j (Ne.symm h.2)⟩
  change m.scopes.tail <:+ out.scopes
  rw [fresh.frame.scopes]
  exact List.tail_suffix _

/-- An exceptional initializer resumes its own exception, with no value
    and no owner published. Placement delete retains the storage address. -/
theorem cancel {id : String} {site : Info}
    (abort : m.cancelPlacement id a = .ok out)
    (change : world γ m ∗ P ⊢ |==> (world γ out ∗ Q)) :
    Fragment γ p (outside m a) ⟨.commitPlacement site id a :: k,vs,.raised ex,m⟩
      ⟨k,vs,.raised ex,out⟩ P Q [] ∧
    out.address (.loc a) = .ok (.ptr a) ∧
    out.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    out.liveScalar? id = none := by
  obtain ⟨_,_,_,_,frame,_⟩ := Memory.cancelPlacement_spec abort
  obtain ⟨gone,addr,load,_⟩ := Memory.cancelPlacement_gap abort .unit
  refine ⟨Fragment.lift ?_ ?_ change,addr,load,gone⟩
  · refine To.step (u := .live (.abortPlacement site id a :: .propagate ex :: k) vs m)
      rfl rfl (Segment.one ?_ rfl)
    exact congrArg (fun t => [t]) (placementAbort_iff.mp
      (.cancel (Memory.cancelPlacement_iff.mpr abort)))
  · refine ⟨List.tail_suffix _,?_,fun j h => frame.other j (Ne.symm h.2)⟩
    change m.scopes.tail <:+ out.scopes
    rw [frame.scopes]
    exact List.tail_suffix _

/-- At entry the receiver's lifetime is already in destruction. The
    waiting siblings remain eligible, independently of the body proof. -/
theorem Sweep.suspended (h : Sweep p (x :: xs) m out)
    (before : m.blocks[x.addr.block]? = some (some b)) :
    let running := destroying m x.addr b
    Ready running xs ∧ ¬ x.Eligible running ∧ running.blocks[x.addr.block]? ≠ some none := by
  have bound := (Array.getElem?_eq_some_iff.mp before).choose
  have active : (destroying m x.addr b).blocks[x.addr.block]? =
      some (some {b with phase := .destroying}) := by
    simp [destroying, Array.getElem?_push,bound,Nat.ne_of_lt bound]
  refine ⟨?_,?_,?_⟩
  · intro y mem
    have ne : x.addr.block ≠ y.addr.block := fun same =>
      (List.nodup_cons.mp h.once.1).1 (List.mem_map.mpr ⟨y,mem,same.symm⟩)
    obtain ⟨c,present,props⟩ := h.ready y (.tail _ mem)
    have lt := (Array.getElem?_eq_some_iff.mp present).choose
    refine ⟨c,?_,props⟩
    simpa [destroying,Array.getElem?_push,lt,Nat.ne_of_lt lt,ne,Ne.symm ne] using present
  · rintro ⟨_,slot,_,live,_⟩
    rw [active] at slot
    cases slot
    contradiction
  · rw [active]
    intro bad
    cases bad

end Theseus.Framework.LifetimeComposition
