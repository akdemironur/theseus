import Theseus.Library.Mini.HistoryAssign

/-! Compose an admissible history, move assignment, and a second
admissible history on the moved-from donor. The single plan remains
owned throughout. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def transaction (s t : Site) (pos : Position) (left right : List Call) (k : Code) :=
  code left (.exec (transfer pos s.id t.id) :: code right k)

def space (size left right : Nat) :=
  slots size left + (2*(size+left)+2) + slots 0 right

variable {p : Program} {v : View} {pv : PlanView} {borrow : Append.SourceView}
  {γ : GName} {m : Memory} {s t : Site} {q r : State} {b : Budget}
  {k : Code} {vs : Stack} {w : Word} {Φ : Post} {R : Assertion}
  {es fs : List Call} {ops more : List Op}

/-- The postcondition returns both traces, the exact destructor word,
the recipient's original evidence of borrowing from the donor, and
the transferred blocks' original contents. The receiver's superseded
dynamic storage remains retired through the donor's new history. -/
theorem exchange (pos : Position) (spec : Spec p v pv borrow)
    (share : Shared v pv) (assign : Transfer.Assignment p v pv)
    (pair : Pair v pv m s q t r b)
    (dst : m.lookup s.id = .ok (.loc s.loc)) (src : m.lookup t.id = .ok (.loc t.loc))
    (first : Admits p v pv borrow s m q b es ops)
    (second : ∀ store c, store.lookup t.id = .ok (.loc t.loc) →
      Ready v pv t store (State.empty r.plan) c →
      Admits p v pv borrow t store (State.empty r.plan) c fs more)
    (ordinary : Object.Ordinary k) (free : Free m k)
    (room : m.blocks.size + space q.size ops.length more.length ≤ 2^31)
    (next : ∀ mid u c rs fresh out z d ts,
      Trace s m q b ops mid u c rs → Shift mid fresh s t u r →
      Trace t fresh (State.empty r.plan) (counted c u.items) more out z d ts →
      Pair v pv out t z s r d →
      (∀ j, r.dynamic j → out.blocks[j]? = m.blocks[j]?) →
      (∀ j, u.dynamic j → out.blocks[j]? = some none) →
      heap γ out ∗ Transfer.owners v pv γ t z s r d ∗ R ⊢
        wp p (.live k vs out) (w ++ events rs ++ releases u.items ++ events ts) Φ) :
    heap γ m ∗ Transfer.owners v pv γ s q t r b ∗ R ⊢
      wp p (.live (transaction s t pos es fs k) vs m) w Φ := by
  unfold space at room
  have ord : Object.Ordinary (.exec (transfer pos s.id t.id) :: code fs k) :=
    fun a h => ordinary_code ordinary a h
  have avail : Free m (.exec (transfer pos s.id t.id) :: code fs k) :=
    fun j hi => free_code free j hi
  refine beside spec share pair first ord avail (by omega) ?_
  intro mid u c rs ready trace
  obtain ⟨cost,effect,limit⟩ := trace.cost
  have growth := trace.growth
  have left := effect.added.size
  have name (id) : mid.lookup id = m.lookup id := by
    simp only [Memory.lookup,effect.added.scopes]
  refine switch pos assign ready ((name _).trans dst) ((name _).trans src)
    (ordinary_code ordinary) (by omega) ?_
  intro fresh move active
  have named : fresh.lookup t.id = .ok (.loc t.loc) := by
    simpa only [Memory.lookup,move.effect.scopes,effect.added.scopes] using src
  have sz := move.effect.size
  have legal := second _ _ named active.active
  refine beside spec share active legal ordinary (fun j le => free j (by omega))
    (by change fresh.blocks.size + slots 0 more.length ≤ _;omega) ?_
  intro out z d ts final history
  refine next mid u c rs fresh out z d ts trace move history final ?_ ?_
  · intro j dyn
    have lt := spec.bound pair.other (.inl (.inr dyn))
    exact (active.saved share history j (by omega) (.inr dyn)).trans
      ((move.intact j dyn).trans (pair.saved share trace j lt (.inr dyn)))
  · exact fun j dyn => history.cost.choose_spec.1.added.dead j (move.effect.freed _ dyn)

end Theseus.Library.Mini.History
