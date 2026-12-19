import Std

/-! Two worker lifecycles, one mutex and ordinary accesses to the shared
object. The scheduler projects away worker-local pure and blocked steps. -/
namespace Theseus.Library.Concurrent.Race

inductive Stage where
  | pending
  | active
  | joined
  deriving DecidableEq, Repr

structure Control where
  status : Bool → Stage
  owner : Option Bool

def Control.initial : Control := ⟨fun _ => .pending,none⟩

def Control.set (s : Control) (tid : Bool) (v : Stage) : Control :=
  { s with status := fun t => if t = tid then v else s.status t }

@[simp] theorem Control.set_self (s : Control) (t : Bool) (v : Stage) :
    (s.set t v).status t = v := by simp [Control.set]

@[simp] theorem Control.set_other (s : Control) {t u : Bool} (v : Stage) (ne : t ≠ u) :
    (s.set t v).status u = s.status u := by simp [Control.set,Ne.symm ne]

@[simp] theorem Control.set_owner (s : Control) (t : Bool) (v : Stage) :
    (s.set t v).owner = s.owner := rfl

inductive Event where
  | before
  | start (tid : Bool)
  | lock (tid : Bool)
  | access (tid : Bool)
  | unlock (tid : Bool)
  | join (tid : Bool)
  | after
  deriving DecidableEq, Repr

inductive Next (s : Control) : Event → Control → Prop
  | before : (∀ t, s.status t = .pending) → Next s .before s
  | start {t} : s.status t = .pending → Next s (.start t) (s.set t .active)
  | lock {t} : s.status t = .active → s.owner = none →
    Next s (.lock t) { s with owner := some t }
  | access {t} : s.owner = some t → Next s (.access t) s
  | unlock {t} : s.owner = some t → Next s (.unlock t) { s with owner := none }
  | join {t} : s.status t = .active → s.owner ≠ some t → Next s (.join t) (s.set t .joined)
  | after : (∀ t, s.status t = .joined) → Next s .after s

inductive Trace : List Event → Control → Prop
  | nil : Trace [] .initial
  | snoc {h s e s'} : Trace h s → Next s e s' → Trace (h ++ [e]) s'

end Theseus.Library.Concurrent.Race
