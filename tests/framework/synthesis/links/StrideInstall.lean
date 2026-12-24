import StridePublic
import TemplateStride

/-! Activate the two references, keeping the caller's blocks as a separate
    projection. Bind the actual header at the loop and at dispatch.
    The account for each write uses the store at that particular step. -/
noncomputable section
namespace Theseus.Tests.InferStride
open Framework Framework.VC Framework.Propagation PropagationCases StrideSource
open Logic Logic.Indexed PropagationStride Templates Iris Iris.BI
local bi (IProp CppGF)

structure Slots (d : Domain) (x : Int) (m : Memory) : Prop where
  cursor : ∃ b, Slot m d.cursor b d.generation .int .live (.num x)
  limit : ∃ b, Slot m d.target b d.epoch .int .live (.num d.limit)

def binding (d : Domain) (m : Memory) : Memory :=
  { m with scopes := {names := [("d1",d.target),("d0",d.cursor)]} :: m.scopes }

def active (d : Domain) (m : Memory) := (binding d m).enter

variable {d : Domain} {m u : Memory} {x : Int} {k : Code} {vs : Stack}
  {p : Program} {i : Info} {args : Stack} {order : List Nat}

theorem Slots.atSite (s : Slots d x m) : At d x (active d m) :=
  ⟨rfl,rfl,⟨_,s.cursor.choose_spec.transport rfl s.cursor.choose_spec.runtime⟩,
    ⟨_,s.limit.choose_spec.transport rfl s.limit.choose_spec.runtime⟩⟩

def result : Expr :=
  let loc := "tests/framework/synthesis/PropagationStride.hpp:7:10"
  .cast ⟨.int,.prvalue,loc⟩ "LValueToRValue" (.var ⟨.int,.lvalue,loc⟩ "d0")
def rest (k : Code) : Code :=
  .exec (.ret (some result)) :: .leave :: .endCall strideDecl.key .int :: k

theorem enter (link : Header.Linked program p) (s : Slots d x m)
    (given : gather order args = ([.loc d.cursor,.loc d.target],vs)) :
    To p (.live (.invoke i strideDecl.key order :: k) args m)
      (.live (.exec strideSite.statement :: rest k) vs (active d m)) := by
  let one : Memory := { m with scopes := {names := [("d0",d.cursor)]} :: m.scopes }
  obtain ⟨l,first⟩ := s.cursor
  obtain ⟨r,second⟩ := s.limit
  have start : m.enter.element d.cursor = .ok l := first.element
  have bound : one.element d.target = .ok r := second.element
  have h₁ : bindParam m.enter ⟨"d0",.int,true⟩ (.loc d.cursor) = .ok one := by
    simp [bindParam,Memory.bind,start,Bind.bind,Except.bind]
    rfl
  have h₂ : bindParam one ⟨"d1",.int,true⟩ (.loc d.target) = .ok (binding d m) := by
    simp [bindParam,Memory.bind,bound,Bind.bind,Except.bind]
    rfl
  let body := [strideSite.statement,.ret (some result)]
  have code : p.funcs.find? (·.name == strideDecl.key) =
      some ⟨strideDecl.key,[⟨"d0",.int,true⟩,⟨"d1",.int,true⟩],.int,.block body,false⟩ :=
    link.function strideDecl.found
  have direct : isVirtual strideDecl.key = false := rfl
  have ordinary : isMethod p strideDecl.key = false := by
    simp [isMethod,code,direct]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,first.runtime]
  have dispatchOk : enterFunction p strideDecl.key [.loc d.cursor,.loc d.target] k vs m =
      .ok (.live (.exec (.block body) :: .endCall strideDecl.key .int :: k) vs (binding d m)) := by
    simp [enterFunction,code,runtime,List.foldlM,h₁,h₂,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine To.step (u := .live (.exec (.block body) :: .endCall strideDecl.key .int :: k)
    vs (binding d m)) ?_ rfl Arguments.block
  change [(dispatch p (.invoke i strideDecl.key order) k args m).2] = _
  simp [dispatch,direct,invoke,given,ordinary,code,dispatchOk,checked]

theorem leave (s : Slots d x m) :
    To p (.live (rest k) vs (active d m)) (.live k (.num x :: vs) m) := by
  have h := s.atSite
  have read : Eval p result (active d m) (.num x) (active d m) :=
    eval_read (Eval.var h.current) h.cursor.choose_spec (by simp)
  refine (Arguments.ret read).trans ((Arguments.jumpScope rfl).trans ?_)
  exact To.step rfl rfl (Arguments.leave rfl)

structure Ledger where
  valid : Domain → Nat → Memory → Memory → Prop
  start : ∀ {d m}, Slots d d.initial m → valid d 0 m m
  next : ∀ {d n m u b x}, valid d n m u →
    Slot u d.cursor b d.generation .int .live (.num x) →
    Slots d (x+3) (put u d.cursor b (.num (x+3))) →
    valid d (n+1) m (put u d.cursor b (.num (x+3)))
  finish : ∀ {d n m u}, valid d n m u → Frame d m u

theorem checkGuard (s : Slots d x m) :
    OrdinaryEval p test (active d m) (boolean (decide (x < d.limit))) (active d m) :=
  .plain (Eval.binary (eval_read (Eval.var s.atSite.current) s.atSite.cursor.choose_spec (by simp))
    (eval_read (Eval.var s.atSite.target) s.atSite.limit.choose_spec (by simp)) rfl rfl rfl rfl)

theorem stepAt {n : Nat} {log : Ledger} (h : log.valid d n m u)
    (s : Slots d x u) (fits : Fits (x + 3)) :
    ∃ out, CheckedExec p PropagationStride.step (active d u) (active d out) ∧
      Slots d (x+3) out ∧ log.valid d (n+1) m out ∧ out.blocks.size = u.blocks.size := by
  obtain ⟨b,left⟩ := s.cursor
  obtain ⟨c,right⟩ := s.limit
  let out := put u d.cursor b (.num (x+3))
  have next : Slots d (x+3) out :=
    ⟨⟨_,left.after trivial⟩,c,right.transport (by simp [out,put,d.apart]) right.runtime⟩
  have slot : Slot (active d u).enter d.cursor b d.generation .int .live (.num x) :=
    left.transport rfl left.runtime
  have lit : Eval p (.lit (Recurrence.r literalSite) 3) (active d u).enter (.num 3) (active d u).enter := by
    have eq : literal (Recurrence.r literalSite) 3 = .num 3 := by
      change convert .int 3 = _
      simp [convert,Ty.modulus,Ty.bits,Ty.signed,show (Ty.int == Ty.bool) = false by rfl]
    rw [← eq]
    exact Eval.lit
  refine ⟨out,?_,next,log.next h left next,by simp [out,put]⟩
  intro k vs _
  refine Arguments.block.trans ?_
  refine (Exec.discard (eval_increase rfl lit (Eval.var (show (active d u).enter.lookup "d0" = .ok (.loc d.cursor) by rfl)) slot fits) _ _).trans ?_
  exact Arguments.leave (m := (active d out).enter) rfl

def snapshot (log : Ledger) (d : Domain) (m : Memory) (a : Point) (v : Memory) :=
  ∃ u, v = active d u ∧ Slots d (value d a) u ∧ log.valid d a.tick m u

def annotated (arm : Facts .stride) (log : Ledger) (d : Domain) (m : Memory) :=
  { Templates.Stride.annotated arm d (active d m) with
    footprint := snapshot log d m
    move := fun a u _ b v => b = move (profile .stride) a ∧ snapshot log d m b v ∧
      v.blocks.size = u.blocks.size }

def released (log : Ledger) (d : Domain) (m : Memory) (y : Int) (v : Memory) :=
  ∃ out, v = active d out ∧ Slots d y out ∧ log.valid d ((length d + 2)/3) m out

theorem walk (link : Header.Linked program p) (arm : Facts .stride) (log : Ledger)
    (h : Slots d d.initial m) (room : m.blocks.size ≤ 2^31) (phase : Object.Ordinary k) :
    Traversal p strideSite.statement (active d m) k vs (answer d) 0 (At d) (released log d m) := by
  refine Plan.run (test := test) (step := PropagationStride.step) (strideSite.link link)
    (annotated arm log d m) (start (length d)) rfl phase ⟨rfl,arm.init _⟩
    ⟨m,rfl,by simpa [value,start] using h,log.start h⟩ rfl rfl room
    ?_ ?_ ?_ (fun _ _ _ _ _ info => info.change.2.1) ?_ (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ info => info.change.2.2) ?_ ?_
    (fun _ _ _ h => congrArg (fun z : Memory => z.blocks.size) h.checked.2)
  · intro a u current
    obtain ⟨w,rfl,s,_⟩ := current.owns
    exact ⟨_,_,⟨rfl,rfl⟩,checkGuard s⟩
  · intro a u v current
    obtain ⟨yes,rfl⟩ := current.checked
    obtain ⟨w,rfl,s,history⟩ := current.owns
    obtain ⟨out,run,next,logged,size⟩ := stepAt (p := p) history s (safe (of_decide_eq_true yes.symm))
    refine ⟨move (profile .stride) a,active d out,run,rfl,⟨out,rfl,?_,logged⟩,size⟩
    have eq : value d (move (profile .stride) a) = value d a + 3 := by
      change d.initial + ((a.x+3 : Nat) : Int) = d.initial + (a.x : Int) + 3
      omega
    rw [eq]; exact next
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact ⟨info.holds.1,(arm.step info.holds.2
      (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).1⟩
  · intro a u v b w info
    obtain ⟨rfl,_⟩ := info.change
    exact (arm.step info.holds.2 (guard info.holds.1 (of_decide_eq_true info.checked.1.symm))).2
  all_goals
    intro a u v info
    obtain ⟨stop,rfl⟩ := info.checked
    have limit : a.size = length d := info.holds.1
    have stride : a.x = 3*a.tick := (arm.read info.holds.2).stride
    have done : allowed (profile .stride) a .exhausted := by
      have g := of_decide_eq_false stop.symm
      change a.size ≤ a.x
      unfold length at limit
      unfold value at g
      omega
    have cap : a.x < a.size + 3 := (arm.stop info.holds.2 done).2.1
    have lower : a.size ≤ a.x := (arm.stop info.holds.2 done).1
    have rounds : (length d + 2)/3 = a.tick := by omega
    have eq : value d a = answer d := by unfold value answer; omega
    obtain ⟨out,rfl,data,last⟩ := info.owns
    rw [eq] at data
    first | exact data.atSite | exact ⟨out,rfl,data,rounds.symm ▸ last⟩

def Linked := ∀ {p : Program}, Header.Linked program p → StrideClient.Spec p strideDecl.key

theorem install (log : Ledger) (arm : Facts .stride) : Linked := by
  intro p link γ m k vs a b g h x lim lo hi margin apart room phase i order stack args
  let d : Domain := ⟨x,lim,a,b,g,h,lo,hi,margin,apart⟩
  have info : heap γ m ∗ owns γ d d.initial ⊢ ⌜Slots d d.initial m⌝ := by
    unfold owns
    iintro ⟨W,C,T⟩
    ihave %left := Indexed.agreement $$ [$W $C]
    ihave %right := Indexed.agreement $$ [$W $T]
    ipureintro
    exact ⟨left,right⟩
  apply Rule.inspect info
  intro start
  have ordinary : Object.Ordinary (rest k) := phase
  obtain ⟨mid,_,⟨out,rfl,finish,history⟩,_,_,path⟩ := walk (vs := vs) link arm log start room ordinary
  have frame := log.finish history
  have run := (enter (i := i) (k := k) link start args).trans (path.trans (leave finish))
  refine Rule.lift (out := out) (exit := .value (.num (answer d))) run ?_
  have update : heap γ m ∗ integer γ d.cursor d.generation d.initial ⊢ |==>
      (heap γ out ∗ integer γ d.cursor d.generation (answer d)) :=
    inventory.update frame.others (.element finish.cursor.choose_spec)
  change heap γ m ∗ owns γ d d.initial ⊢ |==>
    (heap γ out ∗ (⌜_⌝ ∗ owns γ d (answer d)))
  unfold owns
  iintro ⟨W,C,T⟩
  imod update $$ [$W $C] with ⟨W,C⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,frame.write⟩

#print axioms walk
#print axioms install
end Theseus.Tests.InferStride
