import Theseus.Framework.ProtocolCharge

/-! Decode public wrapper events from their worker identities. This is a
projection of Trace. Scheduling silent machine ticks, choosing a reachable
path and proving that the physical methods implement the model remain
separate obligations. -/
namespace Theseus.Framework.Protocol.Schedule
open Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X}
    {ws : Workers O A} {x : X} {s u : Boundary O A X}
    {h g : Log O A} {t : Bool} {ts : List Bool} {e : Event O A}

def actor : Event O A → Bool
  | .call t .. | .commit t .. | .ret t .. => t

def emit (d : Model O A X) (s : Boundary O A X) (t : Bool) : Option (Event O A) :=
  let w := s.workers t
  match w.pc with
  | .idle => w.todo.head?.map fun op => .call t w.seq w.last op
  | .wait op => some (.commit t w.seq (d.apply t op w.last s.current).1.1)
  | .reply a => some (.ret t w.seq a)

private theorem emits (ok : Allows d s e) : emit d s (actor e) = some e := by
  cases ok with
  | call idle todo => simp [actor,emit,idle,todo]
  | commit waiting effect => simp [actor,emit,waiting,effect]
  | ret ready => simp [actor,emit,ready]

theorem allowed (hit : emit d s t = some e) : Allows d s e ∧ actor e = t := by
  cases pc : (s.workers t).pc with
  | idle =>
    cases todo : (s.workers t).todo with
    | nil => simp [emit,pc,todo] at hit
    | cons op os =>
      simp [emit,pc,todo] at hit
      subst e
      exact ⟨.call pc todo,rfl⟩
  | wait op =>
    simp [emit,pc] at hit
    subst e
    exact ⟨.commit (z := (d.apply t op (s.workers t).last s.current).1.2)
      (y := (d.apply t op (s.workers t).last s.current).2) pc rfl,rfl⟩
  | reply a =>
    simp [emit,pc] at hit
    subst e
    exact ⟨.ret pc,rfl⟩

def decode (d : Model O A X) (s : Boundary O A X) : List Bool → Option (Boundary O A X)
  | [] => some s
  | t :: rest => (emit d s t).bind fun event => decode d (advance d s event) rest

private theorem append (d : Model O A X) (s : Boundary O A X) (ts tail : List Bool) :
    decode d s (ts ++ tail) = (decode d s ts).bind fun mid => decode d mid tail := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [List.cons_append,decode,decode]
    cases emit d s t with
    | none => rfl
    | some next => exact ih _

theorem recover (ok : Extension d s h u) : decode d s (h.map actor) = some u := by
  induction ok with
  | empty => rfl
  | snoc _ next ih =>
    rw [List.map_append,append,ih]
    simp only [List.map_cons,List.map_nil,Option.bind_some,decode,emits next]

theorem sound (hit : decode d s ts = some u) :
    ∃ h, Extension d s h u ∧ h.map actor = ts := by
  induction ts generalizing s with
  | nil =>
    obtain rfl := Option.some.inj hit
    exact ⟨[],.empty,rfl⟩
  | cons t ts ih =>
    rw [decode] at hit
    cases key : emit d s t with
    | none => simp [key] at hit
    | some e =>
      rw [key] at hit
      obtain ⟨ev,eq⟩ := allowed key
      obtain ⟨h,tail,ids⟩ := ih (s := advance d s e) hit
      have first : Extension d s [e] (advance d s e) := .snoc .empty ev
      exact ⟨e :: h,first.append tail,by rw [List.map_cons,eq,ids]⟩

theorem roundTrip (tr : Trace c d ws h x) :
    decode d (start c d) (h.map actor) = some (replay c d h) := recover (agree tr).run

theorem unique {vs : Workers O A} {y : X}
    (a : Trace c d ws h x) (b : Trace c d vs g y) (same : h.map actor = g.map actor) :
    h = g ∧ ws = vs ∧ x = y := by
  have eq := roundTrip a
  rw [same,roundTrip b] at eq
  have states := (Option.some.inj eq).symm
  exact ⟨(agree a).log.symm.trans ((congrArg Boundary.log states).trans (agree b).log),
    (agree a).workers.symm.trans ((congrArg Boundary.workers states).trans (agree b).workers),
    (agree a).model.symm.trans ((congrArg Boundary.current states).trans (agree b).model)⟩

theorem accepts (hit : decode d (start c d) ts = some u) :
    Ledger c d u.workers u.log u.current ∧ u.log.map actor = ts ∧ replay c d u.log = u := by
  obtain ⟨h,run,eq⟩ := sound hit
  have same : u.log = h := run.exact.2
  exact ⟨issue (run.sound .empty),same.symm ▸ eq,by rw [same]; exact run.exact.1⟩

theorem impossible (miss : decode d (start c d) ts = none)
    (same : h.map actor = ts) : ¬Trace c d ws h x := by
  intro tr
  have hit := roundTrip tr
  rw [same,miss] at hit
  contradiction

#print axioms emits
#print axioms allowed
#print axioms append
#print axioms recover
#print axioms sound
#print axioms roundTrip
#print axioms unique
#print axioms accepts
#print axioms impossible
end Theseus.Framework.Protocol.Schedule
