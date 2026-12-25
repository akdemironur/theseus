import Theseus.Framework.FailedMembers
import Theseus.Framework.Resumption
import Theseus.Framework.ScalarFrame

/-! Source proofs thread the stack of completed children and change
direction at the constructor throw. Obligations for the unstarted suffix
and the failed parent are checked during propagation. -/
noncomputable section
namespace Theseus.Framework.Failure
open Logic Iris Iris.BI RollbackTrace
local bi (IProp CppGF)

/-- Every failed ticket corresponds to a real cut at a pending
registration. The receiver cannot appear in its own cleanup queue. -/
def Cuts (p : Program) (s : State) (lost : List Ticket) :=
  ∀ t ∈ lost, ∃ w ex k vs m b ts,
    Segment p s (.live (.propagate ex :: .drop :: .register t.dtor (.loc t.addr) :: k) vs m) w ∧
    Aborted m t.addr b ts ∧ b.generation = t.generation ∧
    ∀ u ∈ ts, u.addr.block ≠ t.addr.block

theorem Cuts.pre {p s t lost w} (h : Cuts p t lost)
    (path : Segment p s t w) : Cuts p s lost := by
  intro ticket mem
  obtain ⟨_,_,_,_,_,_,_,before,facts⟩ := h ticket mem
  exact ⟨_,_,_,_,_,_,_,path.trans before,facts⟩

abbrev TracePost := List Ticket → List Ticket → State → Prop

def word (pending : List Ticket) : Word :=
  pending.reverse.map Event.adopted ++ pending.map Event.entered

/-- The first argument to the continuation lists the children in cleanup
order. The second lists failed activations from innermost to outermost. -/
def Build (p : Program) (s : State) (pending : List Ticket) (Q : TracePost) : Prop :=
  ∃ fresh lost t,
    Segment p s t (fresh.reverse.map Event.adopted ++ (fresh ++ pending).map Event.entered) ∧
    Cuts p s lost ∧ Q (fresh ++ pending) lost t

def Unwind (p : Program) (s : State) (pending : List Ticket) (Q : List Ticket → State → Prop) : Prop :=
  ∃ lost t, Segment p s t (pending.map Event.entered) ∧ Cuts p s lost ∧ Q lost t

variable {p : Program} {s t : State} {Q : TracePost} {R : List Ticket → State → Prop}
  {xs ys : List Ticket} {m out : Memory} {k : Code} {vs : Stack}
  {x : Addr} {b : Block} {d : String} {ex : ExceptionObject}

theorem Build.step (path : To p s t) (rest : Build p t xs Q) : Build p s xs Q := by
  obtain ⟨more,lost,dest,endPath,cuts,done⟩ := rest
  exact ⟨more,lost,dest,path.trans endPath,cuts.pre path,done⟩

theorem Build.adopt {item : Ticket} (path : Segment p s t [.adopted item])
    (rest : Build p t (item :: xs) Q) : Build p s xs Q := by
  obtain ⟨more,lost,dest,endPath,cuts,done⟩ := rest
  refine ⟨more ++ [item],lost,dest,?_,cuts.pre path,?_⟩
  · simpa using path.trans endPath
  · simpa using done

theorem Build.failed (path : To p s (.live (.propagate ex :: k) vs out))
    (release : Unwind p (.live (.propagate ex :: k) vs out) xs (Q xs)) :
    Build p s xs Q := by
  obtain ⟨lost,dest,drain,cuts,done⟩ := release
  exact ⟨[],lost,dest,path.trans drain,cuts.pre path,done⟩

theorem Unwind.step (path : To p s t) (rest : Unwind p t xs R) :
    Unwind p s xs R := by
  obtain ⟨lost,dest,endPath,cuts,done⟩ := rest
  exact ⟨lost,dest,path.trans endPath,cuts.pre path,done⟩

theorem Unwind.abort {a : Addr} {all : List Ticket}
    (broken : Aborted m a b xs) (debt : all = xs ++ ys)
    (cleanup : Retire p xs m out)
    (rest : Unwind p (.live (.propagate ex :: k) vs (out.finishDestruction (.loc a)))
      ys (fun lost => R (⟨a,b.generation,d⟩ :: lost))) :
    Unwind p (.live (.propagate ex :: .drop :: .register d (.loc a) :: k) vs m) all R := by
  obtain ⟨lost,dest,endPath,cuts,done⟩ := rest
  have pre := broken.resume (d := d) (ex := ex) (k := k) (vs := vs) cleanup
  refine ⟨⟨a,b.generation,d⟩ :: lost,dest,?_,?_,done⟩
  · rw [debt,List.map_append]
    exact pre.trans endPath
  · intro t mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,_,_,_,_,_,_,.refl,broken,rfl,broken.excluded⟩
    · exact cuts.pre pre t mem

theorem Unwind.caught {hs : Handlers} {saved : Stack}
    (ready : R [] (.live (.propagate ex :: .handler hs saved :: k) vs m)) :
    Unwind p (.live (.propagate ex :: .handler hs saved :: k) vs m) [] R :=
  ⟨[],_,.refl,(fun _ h => by cases h),ready⟩

structure Expect where
  (entered failed : List String)
  (restored answer : Int)

def names (p : Program) (cs : List String) :=
  cs.map fun name => ((p.records.find? (·.name == name)).bind (·.dtor)).getD ""

structure Inventory (p : Program) (goal : Expect) (xs lost : List Ticket) : Prop where
  called : xs.map Ticket.dtor = names p goal.entered
  skipped : lost.map Ticket.dtor = names p goal.failed
  separate : ((xs ++ lost).map (·.addr.block)).Nodup

def Reclaimed (m out : Memory) (ex : ExceptionObject) :=
  (List.range out.blocks.size).all
    (fun j => decide (j < m.blocks.size) || ex.loc == .loc ⟨j,0⟩ || out.blocks[j]?.join.isNone) = true

theorem Reclaimed.atSlot (h : Reclaimed m out ex) {j : Nat} (lo : m.blocks.size ≤ j)
    (hi : j < out.blocks.size) (other : (ex.loc == .loc ⟨j,0⟩) = false) :
    out.blocks[j]? = some none := by
  have fact := List.all_eq_true.mp h j (List.mem_range.mpr hi)
  rw [decide_eq_false (Nat.not_lt.mpr lo),other,Array.getElem?_eq_getElem hi] at fact
  rw [Array.getElem?_eq_getElem hi]
  cases hslot : out.blocks[j] <;> simp [hslot] at fact ⊢

variable {goal : Expect} {g : Nat}

def Handler (p : Program) (goal : Expect) (m : Memory) (x : Addr) (g : Nat) : TracePost :=
  fun pending lost t => Inventory p goal pending lost ∧
    ∃ ex hs saved k vs out b, t = resume (.handler hs saved :: k) vs (.raised ex) out ∧
      HasInt out x b goal.restored ∧ b.generation = g ∧ Reclaimed m out ex ∧ Preserves m out x ∧
      ∀ c, HasInt out x c goal.restored → To p t (.final (.normal goal.answer))

theorem Handler.ready {n : Int} {lost : List Ticket} {hs : Handlers} {saved : Stack}
    (order : Inventory p goal xs lost)
    (restored : HasInt out x b n)
    (value : n = goal.restored)
    (generation : b.generation = g)
    (reclaimed : Reclaimed m out ex)
    (frame : Preserves m out x)
    (tail : ∀ c, HasInt out x c n →
      To p (.live (.propagate ex :: .handler hs saved :: k) vs out) (.final (.normal goal.answer))) :
    Handler p goal m x g xs lost (.live (.propagate ex :: .handler hs saved :: k) vs out) := by
  subst n
  exact ⟨order,ex,hs,saved,k,vs,out,b,rfl,restored,generation,reclaimed,frame,tail⟩

/-- A cut after all construction frames have been retired and before
the catch starts. The borrowed scalar has the original generation and
all storage allocated since the declaration except the exception is gone. -/
def Checkpoint (p : Program) (s : State) (goal : Expect) (xs : List Ticket) :=
  ∃ i ctor arg id target k vs m x b n ex hs saved tail stack out c,
    let start := State.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m
    let resumeAt := Instr.handler hs saved :: tail
    To p s start ∧ m.lookup id = .ok (.loc x) ∧ HasInt m x b n ∧
    Segment p start (.live (.propagate ex :: resumeAt) stack out) (word xs) ∧
    HasInt out x c goal.restored ∧ c.generation = b.generation ∧
    Reclaimed m out ex ∧ Preserves m out x ∧
    ∀ γ, Action γ p start m (point γ x b.generation n) resumeAt stack (.raised ex)
      out (word xs) (point γ x c.generation goal.restored)

theorem Checkpoint.pre (h : Checkpoint p t goal xs) (path : To p s t) :
    Checkpoint p s goal xs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,start,facts⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,path.trans start,facts⟩

/-- Public predicate. The observation word specifies identities and order,
including the generation of every adoption and entry. -/
def Verified (p : Program) (goal : Expect) : Prop :=
  ∃ xs lost, Inventory p goal xs lost ∧ Cuts p (initial p) lost ∧
    Checkpoint p (initial p) goal xs ∧ ∀ φ : Resumption.Condition, φ (word xs) (.normal goal.answer) → Resumption.Prove p φ

def Begin (p : Program) (s : State) (goal : Expect) : Prop :=
  ∃ xs lost, Inventory p goal xs lost ∧ Cuts p s lost ∧ Checkpoint p s goal xs ∧
    ∀ φ : Resumption.Condition, φ (word xs) (.normal goal.answer) → Resumption.Begin p s φ

theorem beginMain {body : Stmt}
    (entry : initial p = .live [.exec body,.endCall "main" .int] [] {})
    (proof : Begin p (.live [.exec body,.endCall "main" .int] [] {}) goal) :
    Verified p goal := by
  obtain ⟨ts,lost,labels,cuts,checkpoint,path⟩ := proof
  exact ⟨ts,lost,labels,entry.symm ▸ cuts,entry.symm ▸ checkpoint,
    fun φ ok => Resumption.beginMain entry (path φ ok)⟩

theorem Begin.step (path : To p s t) (rest : Begin p t goal) : Begin p s goal := by
  obtain ⟨ts,lost,labels,cuts,checkpoint,h⟩ := rest
  exact ⟨ts,lost,labels,cuts.pre path,checkpoint.pre path,fun φ ok => (h φ ok).step path⟩

theorem Begin.borrow {i arg : Info} {ctor id : String} {target : Param} {z : Int}
    (reference : m.lookup id = .ok (.loc x))
    (live : HasInt m x b z)
    (proof : Build p (.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m)
      [] (Handler p goal m x b.generation)) :
    Begin p (.live (.exec (.decl target (.construct i ctor [.var arg id])) :: k) vs m) goal := by
  obtain ⟨ts,lost,dest,path,cuts,info⟩ := proof
  rw [List.append_nil] at path info
  obtain ⟨order,ex,hs,saved,rest,stack,out,c,rfl,after,same,freed,frame,resume⟩ := info
  refine ⟨ts,lost,order,cuts,?_,?_⟩
  · exact ⟨i,ctor,arg,id,target,k,vs,m,x,b,z,ex,hs,saved,rest,stack,out,c,.refl,reference,live,
      path,after,same,freed,frame,fun _ => Action.lift path (change_point after frame)⟩
  intro φ ok γ
  have act : Action γ p _ m (point γ x b.generation z) (.handler hs saved :: rest) stack (.raised ex)
      out (word ts) (point γ x c.generation goal.restored) :=
    Action.lift path (change_point after frame)
  refine (start_one live).trans ((bupd_mono (act.use ?_)).trans wp_update)
  iintro ⟨W,A⟩
  ihave %fact := agreement γ _ x c.generation goal.restored $$ [$W $A]
  obtain ⟨_,physical,_⟩ := fact
  iapply Resumption.Complete.finish
    (show Resumption.Complete p _ ([] ++ word ts) φ from ⟨_,resume _ physical,ok⟩)

theorem Verified.main (proof : Verified p goal) :
    VerifiedMain p (· = goal.answer) (fun _ => False) := by
  obtain ⟨_,_,_,_,_,valid⟩ := proof
  exact Resumption.verified (valid _ (Eq.refl goal.answer))

/-- Every finite completion has the advertised adoption and retirement
order. No ticket for a failed receiver can enter a destructor. -/
theorem Verified.observed {w : Word} {o : Outcome} (proof : Verified p goal)
    (walk : Walk p .all (initial p) w (.final o)) :
    ∃ xs lost, Inventory p goal xs lost ∧ Cuts p (initial p) lost ∧
      Checkpoint p (initial p) goal xs ∧ w = word xs ∧ o = .normal goal.answer ∧
      ∀ u ∈ lost, Event.entered u ∉ w := by
  obtain ⟨ts,lost,order,cuts,cut,valid⟩ := proof
  have fact := valid (fun v r => v = word ts ∧ r = .normal goal.answer) ⟨rfl,rfl⟩
  obtain ⟨rfl,rfl⟩ := fact.observed walk
  refine ⟨ts,lost,order,cuts,cut,rfl,rfl,?_⟩
  intro u mem hit
  simp [word] at hit
  have separate := order.separate
  rw [List.map_append] at separate
  exact (List.nodup_append.mp separate).2.2 _ (List.mem_map_of_mem hit)
    _ (List.mem_map_of_mem mem) rfl

open Logic RollbackTrace

variable {p : Program} {Q : TracePost} {pending : List Ticket} {m out : Memory}
  {k : Code} {vs : Stack} {ctor name d id : String} {i : Info} {arg : Expr}
  {f : Param} {a x parent : Addr} {b : Block}

theorem Build.localObject
    (reserve : startLocal f (.construct i ctor [arg]) k vs m =
      .live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
    (next : Build p (.live (.eval (.construct i ctor [arg]) :: .initLocal i f a :: k) vs out)
      pending Q) :
    Build p (.live (.exec (.decl f (.construct i ctor [arg])) :: k) vs m) pending Q :=
  next.step (Segment.one (congrArg (fun t => [t]) reserve) rfl)

theorem Build.child
    (direct : setupField f (.construct i ctor [arg]) = .evalField none f (.construct i ctor [arg]))
    (next : Build p (.live (.eval (.construct i ctor [arg]) :: .initField i none f :: k)
      vs m) pending Q) :
    Build p (.live (.exec (.fieldInit f (.construct i ctor [arg])) :: k) vs m) pending Q := by
  apply Build.step _ next
  refine To.step (u := .live (.evalField none f (.construct i ctor [arg]) :: k) vs m) ?_ rfl
    (Segment.one rfl rfl)
  exact congrArg (fun cmd => [State.live (cmd::k) vs m]) direct

theorem Build.scalar {isRef : Bool} {v obj : Value}
    (value : Eval p arg m v m)
    (simple : ∀ k vs, evalField none ⟨id,.int,isRef⟩ arg k vs m =
      .live (.eval arg :: .initField arg.info none ⟨id,.int,isRef⟩ :: k) vs m)
    (receiver : fieldOwner m none = .ok obj)
    (write : m.initField obj ⟨id,.int,isRef⟩ v = .ok out)
    (next : Build p (.live k vs out) pending Q) :
    Build p (.live (.exec (.fieldInit ⟨id,.int,isRef⟩ arg) :: k) vs m) pending Q :=
  next.step (Exec.intField value simple receiver write k vs)

theorem Build.fall (ordinary : name ≠ "main") (quiet : m.actions = [])
    (next : Build p (.live k (.unit :: vs) m.leave) pending Q) :
    Build p (.live (.endCall name .void :: k) vs m) pending Q := by
  refine next.step (To.step ?_ rfl (Arguments.leave quiet))
  change [fallthrough name .void k vs m] = _
  simp [fallthrough,ordinary]
  rfl

theorem Build.drop {v : Value} (next : Build p (.live k vs m) pending Q) :
    Build p (.live (.drop :: k) (v :: vs) m) pending Q :=
  next.step (Segment.one rfl rfl)

theorem Build.register {v : Value}
    (next : Build p (.live k (v :: vs) (m.onExit d v)) pending Q) :
    Build p (.live (.register d v :: k) vs m) pending Q :=
  next.step (To.register d v)

theorem Build.barrier (next : Build p (.live k vs m) pending Q) :
    Build p (.live (.barrier :: k) vs m) pending Q :=
  next.step (Segment.one rfl rfl)

/-- Only the successful initField step changes the outstanding word. The
observed generation belongs to the adopted live subobject, not the parent. -/
theorem Build.publish {target : Value}
    (ty : f.ty = .record name) (owned : f.isRef = false)
    (receiver : fieldOwner m none = .ok target)
    (adopt : m.initField target f (.loc a) = .ok out)
    (present : out.blocks[a.block]? = some (some b))
    (named : b.destructor = some d)
    (next : Build p (.live k vs out) (⟨a,b.generation,d⟩ :: pending) Q) :
    Build p (.live (.initField i none f :: k) (.loc a :: vs) m) pending Q := by
  refine next.adopt (Segment.one ?_ ?_)
  · change [initializeField i none f k (.loc a :: vs) m] = _
    simp [initializeField,pop,receiver,adopt,Bind.bind,Except.bind,Pure.pure,Except.pure,Theseus.checked]
  · simp [observe,owned,ty,present,named]

theorem Build.raise {e : Expr} {n : Int} {v : Value}
    (read : Source.Reads p (Source.Access m) e n) (ty : e.info.ty = .int)
    (runtime : m.inConstant = false)
    (alloc : m.newException .int (.num n) = .ok (out,v))
    (allowed : escapesCleanup ⟨.int,v⟩ (.drop :: k) = false)
    (release : Unwind p (.live (.propagate ⟨.int,v⟩ :: .drop :: k) vs out)
      pending (Q pending)) :
    Build p (.live (.exec (.eval (.raise i (some e))) :: k) vs m) pending Q :=
  Build.failed (To.step rfl rfl
    (To.raiseInt (read m (fun _ _ h => h)) ty runtime alloc allowed)) release

variable {p : Program} {m mid out : Memory} {xs : List Ticket}
    {a x : Addr} {b : Block} {g : Nat} {i : Info}

/-- The receiver and exception barriers are checked against the actual
selected definition. The body must finish normally while unwinding. -/
theorem Retire.explicit (f : Definition p)
    (present : m.blocks[a.block]? = some (some b))
    (live : b.phase = .live) (generation : b.generation = g)
    (_dtor : b.destructor = some f.key)
    (named : f.key.isEmpty = false) (notMain : f.key != "main")
    (launch : ∀ k vs, autoDestroy p f.key (.loc a) k vs m =
      .live (.exec f.fn.body :: .endCall f.key .void :: barrier f.fn.nonThrowing
        (.drop :: .destroyMembers (.loc a) :: barrier f.fn.nonThrowing k)) vs (destroying m a b))
    (body : Exec p f.fn.body (destroying m a b) mid)
    (quiet : mid.actions = []) (leaf : mid.leave.memberActions (.loc a) = [])
    (rest : Retire p xs (mid.leave.finishDestruction (.loc a)) out) :
    Retire p (⟨a,g,f.key⟩ :: xs) m out := by
  subst g
  exact .cons (Dispose.explicit f present live named notMain launch body quiet .nil leaf) rest

/-- Assign through the designated field while the receiver is destroying.
No surviving slot is supplied by the caller as a post-state. -/
theorem overwrite {lhs rhs : Expr} {old z : Int}
    (value : Source.Reads p (Source.Access m.enter) rhs z)
    (dest : Eval p lhs m.enter (.loc x) m.enter)
    (valid : HasInt m.enter x b old) :
    Exec p (.seq [.block [.eval (.binary i "=" lhs rhs)]]) m
      (putInt m.enter x b z).leave := by
  refine ExecList.braced (.cons (Exec.discard (Eval.assign
    (value _ (fun _ _ h => h)) dest valid)) .nil) rfl

end Theseus.Framework.Failure
