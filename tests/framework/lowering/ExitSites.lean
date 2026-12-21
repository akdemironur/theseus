import tests.framework.lowering.Controls

/-! Connect exact reached stores to the two scalar control laws.
    All numeric addresses here belong only to the public input-two witnesses. -/
namespace Theseus.Tests.Lowering.ExitSites
open Framework Framework.Lower

def tailCode (f : Fn) : Pending :=
  [.leave,.perform (.ret f.fallback),.leave,.frame f.key]

def bypass (f : Fn) (m : Memory) := continuePoint f.loop (tailCode f) [] m
def resumed (f : Fn) (m : Memory) := retest f.loop (tailCode f) [] m
def returned (m : Memory) : Config := .live [] [.num 2] m

/-- Read just the store. The proof separately requires the complete
    configuration, tick count and control path for each projection. -/
def storeAt (ord : Lower.Order) (n : Nat) (s : Config) : Memory :=
  match travel ord n s with
  | some (_, .live _ _ m) => m
  | _ => {}

def index : Value := .loc ⟨3,0⟩

/-- The temporary from the skipped iteration is gone before the increment.
    A distinct slot holds the temporary of the returning iteration. -/
structure Stores (f : Fn) (skip test ret done : Memory) : Prop where
  depth : skip.scopes.length = 6
  temporary : skip.leave.lookup f.loop.temp.decl.id = .ok (.loc ⟨5,0⟩)
  expired : skip.leave.leave.blocks[5]? = some none
  induction : skip.leave.leave.lookup f.loop.tick.lhs.decl.id = .ok index
  old : skip.leave.leave.load index = .ok (.num 1)
  tick : unaryOp skip.leave.leave .int "++" false index = .ok (test,index)
  sameScopes : test.scopes = skip.leave.leave.scopes
  remaining : test.scopes.length = 4
  new : test.load index = .ok (.num 2)
  depthRet : ret.scopes.length = 6
  fresh : ret.leave.lookup f.loop.temp.decl.id = .ok (.loc ⟨6,0⟩)
  stillExpired : ret.blocks[5]? = some none
  retired : ret.leave.leave.blocks[6]? = some none
  loopLive : ret.leave.leave.load index = .ok (.num 2)
  loopDead : ret.leave.leave.leave.blocks[3]? = some none
  caller : ret.leave.leave.leave.leave.leave = done

def Segment (n : Nat) (s t : Config) : Prop :=
  Prefix n s t ∧ Steps program .all n s.image t.image ∧ Ledger.Walk program .all s.image [] t.image

structure Passage (f : Fn) (d : Definition program) (caller : Memory) (arg : Value)
    (ord : Lower.Order) (first middle : Nat) (start skip test ret done : Memory) : Prop where
  entry : enterFunction program f.key [arg] [] [] caller = .ok (Certificate.start d.fn start)
  stores : Stores f skip test ret done
  arrived : travel ord first (f.entry start) = some (1,bypass f skip)
  before : Steps program .all first (Certificate.start d.fn start) (bypass f skip).image
  once : ∀ choice, travel choice 13 (bypass f skip) = some (1,resumed f test)
  continuing : Segment 13 (bypass f skip) (resumed f test)
  stopped : travel ord middle (resumed f test) = some (0,returnPoint f ret)
  body : Segment middle (resumed f test) (returnPoint f ret)
  noTick : ∀ choice, travel choice 19 (returnPoint f ret) = some (0,returned done)
  leaving : Segment 19 (returnPoint f ret) (returned done)
  complete :
    Steps program .all (first+13+middle+19+1) (Certificate.start d.fn start) (.final (.normal 2)) ∧
    Ledger.Walk program .all (Certificate.start d.fn start) [] (.final (.normal 2))

private theorem join {a b : Nat} {s t u : Config} (first : Prefix a s t)
    (second : Prefix b t u) : Prefix (a+b) s u := by
  induction first with
  | refl => simpa using second
  | cons e _ ih =>
    rw [Nat.succ_add]
    exact .cons e (ih second)

private theorem segment {n : Nat} {s t : Config} (ready : Clean s) (path : Prefix n s t) :
    Segment n s t ∧ Clean t := by
  obtain ⟨steps,walk,clean⟩ := path.simulate program ready
  exact ⟨⟨path,steps,walk⟩,clean⟩

private theorem connect {f : Fn} {d : Definition program} {caller : Memory} {arg : Value}
    {ord : Lower.Order} {first middle : Nat} {start skip test ret done : Memory}
    (entered : enterFunction program f.key [arg] [] [] caller = .ok (Certificate.start d.fn start))
    (flat : Flat start)
    (sim : ∀ {n : Nat} {t : Config}, Prefix n (f.entry start) t →
      Steps program .all n (Certificate.start d.fn start) t.image ∧
      Ledger.Walk program .all (Certificate.start d.fn start) [] t.image)
    (stores : Stores f skip test ret done)
    (before : travel ord first (f.entry start) = some (1,bypass f skip))
    (body : travel ord middle (resumed f test) = some (0,returnPoint f ret))
    (r : Ref) (addr : Value)
    (operand : f.loop.result = .load f.loop.result.site (.localInt r))
    (read : ret.lookup r.decl.id = .ok addr) (load : ret.load addr = .ok (.num 2)) :
    Passage f d caller arg ord first middle start skip test ret done := by
  have once := fun choice => continue_once choice f.loop (tailCode f) [] skip test
    index index stores.induction stores.tick
  have noTick : ∀ choice, travel choice 19 (returnPoint f ret) = some (0,returned done) := by
    intro choice
    rw [← stores.caller]
    exact return_skips choice f ret _ r addr (.num 2) operand read load
  have front := travel_path before
  have clean := (front.simulate program flat).2.2
  obtain ⟨cont,ready⟩ := segment clean (travel_path (once ord))
  obtain ⟨stop,ready⟩ := segment ready (travel_path body)
  obtain ⟨leave,_⟩ := segment ready (travel_path (noTick ord))
  have finish : Prefix 1 (returned done) (.final (.normal 2)) := .cons (.take ord) .refl
  exact ⟨entered,stores,before,(sim front).1,once,cont,body,stop,noTick,leave,
    sim (join (join (join (join front cont.1) stop.1) leave.1) finish)⟩

def sumSkip := storeAt .left 84 (sum.entry (sumStore 2))
def sumTest := storeAt .left 13 (bypass sum sumSkip)
def sumReturn := storeAt .left 42 (resumed sum sumTest)

/-- The value parameter, total, index and three iteration temporaries all expired. -/
def sumDone : Memory := ⟨#[none,none,none,none,none,none,none],[{}]⟩

def findSkip := Controls.atContinue
def findTest := storeAt .right 13 (bypass find findSkip)
def findReturn := storeAt .right 36 (resumed find findTest)

/-- The reference parameter expires. Its caller's record and member survive. -/
def findDone : Memory :=
  ⟨#[none,some keyBlock,some (numBlock (.num 2)),none,none,none,none],[{owned := [1]}]⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem sumPassage :
    Passage sum sumDef {} (.num 2) .left 84 42 (sumStore 2) sumSkip sumTest sumReturn sumDone :=
  connect (callSum 2) (flatSum 2) (sumSimulation (flatSum 2))
    (by constructor <;> rfl') (by rfl') (by rfl')
    ⟨sum.loop.result.site,⟨"d1",sum.key,[1,0,0]⟩⟩ (.loc ⟨2,0⟩) rfl (by rfl') (by rfl')

theorem findPassage :
    Passage find findDef (findCaller (.num 2)) (.loc ⟨1,0⟩) .right 74 36
      (findStore (.num 2)) findSkip findTest findReturn findDone :=
  connect (callFind _) (flatFind _) (findSimulation (flatFind _))
    (by constructor <;> rfl') (by rfl') (by rfl')
    ⟨find.loop.result.site,find.loop.temp.decl⟩ (.loc ⟨6,0⟩) rfl rfl rfl

end Theseus.Tests.Lowering.ExitSites
