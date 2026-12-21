import tests.framework.lowering.EntryCases

namespace Theseus.Tests.Lowering.EntryControls
open Framework Framework.Lower Framework.Lower.Entry EntryChecked

/-- This uniqueness is local to direct dispatch with an evaluated
    argument. It imposes no order on evaluation in the caller or callee. -/
theorem determined {p : Program} {f : Fn} (d : Dispatch p f)
    {site : String} {a : Actual f} {m : Memory} (runtime : m.inConstant = false)
    {t : State} (step : Step p .all (call site a m) t) : t = (Entry.first site a m).image := by
  have unique : ∀ u, Step p .all (call site a m) u →
      u = Theseus.invoke p (intR site) f.key [0] [] [actual a] m := by
    intro u h
    unfold call at h
    cases h with
    | virtualCall virt => simp [d.ordinary] at virt
    | invoke => rfl
  exact (unique _ step).trans (unique _ (Entry.dispatch d runtime site a)).symm

theorem wrongKinds (n : Int) (addr : Addr) :
    (∀ v : Actual sum, actual v ≠ .loc addr) ∧
    (∀ v : Actual find, actual v ≠ .num n) := by
  constructor
  · intro v
    cases v with
    | byValue => exact fun h => by cases h
    | byRef h => exact (Bool.false_ne_true h).elim
  · intro v
    cases v with
    | byValue h => exact (Bool.false_ne_true h.symm).elim
    | byRef => exact fun h => by cases h

theorem nullStops (site : String) (m : Memory) {n : Nat} {s : Config}
    (path : FromCall site (findArg Addr.null) m n (.afterBind s)) :
    n = 1 ∧ s = .final (.fault (.ub (site ++ ": " ++ "null pointer"))) :=
  Entry.failed (e := .ub "null pointer") rfl path

theorem hiddenNull (site : String) (m : Memory) (runtime : m.inConstant = false)
    (pc : Code) (vs : Stack) (out : Memory) :
    ¬ Step program .all (call site (findArg Addr.null) m) (.live pc vs out) := by
  intro h
  have bad := determined findDispatch runtime h
  change State.live pc vs out = .final (.fault (.ub (site ++ ": " ++ "null pointer"))) at bad
  cases bad

theorem pastEnd (site : String) (v : Value) :
    Step program .all (call site (findArg ⟨1,1⟩) (findCaller v))
      (.final (.fault (.ub (site ++ ": " ++ "out-of-bounds access")))) :=
  Entry.dispatch findDispatch rfl site (findArg ⟨1,1⟩)

theorem noCopy (site : String) (v : Value) {out : Memory} (copied : out.blocks.size = 4) :
    ¬ Step program .all (call site (findArg ⟨1,0⟩) (findCaller v)) (find.entry out).image := by
  intro h
  have eq := determined findDispatch rfl h
  have same : out = findStore v := by
    change State.live _ _ out = .live _ _ (findStore v) at eq
    exact (State.live.inj eq).2.2
  subst out
  exact (by decide : (3 : Nat) ≠ 4) copied

theorem noSkippedSlot (site : String) (x : Int) :
    ¬ Step program .all (call site (sumArg x) {}) (sum.entry {}).image := by
  intro h
  have eq := determined sumDispatch rfl h
  have same : ({} : Memory) = sumStore x := by
    change State.live _ _ {} = .live _ _ (sumStore x) at eq
    exact (State.live.inj eq).2.2
  exact (by decide : (1 : Nat) ≠ 2) (congrArg (fun s => s.blocks.size) same)

#print axioms determined
#print axioms wrongKinds
#print axioms nullStops
#print axioms hiddenNull
#print axioms pastEnd
#print axioms noCopy
#print axioms noSkippedSlot
end Theseus.Tests.Lowering.EntryControls
