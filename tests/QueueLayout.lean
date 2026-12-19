import Theseus.Library.Queue.Access
import Theseus.Library.Queue.Links

/-! The same header equations in independently imported programs,
plus controls on the field identities used by the symbolic proof. -/

open Theseus Theseus.Library.Queue Theseus.Library.Circular

example : clientA.funcs.find? (·.name == pushName) = some Source.push := Source.push_def linkA
example : clientB.funcs.find? (·.name == pushName) = some Source.push := Source.push_def linkB
example : clientA.funcs.find? (·.name == popName) = some Source.pop := Source.pop_def linkA
example : clientB.funcs.find? (·.name == popName) = some Source.pop := Source.pop_def linkB
example : clientB.records.find? (·.name == cls) = some Source.record := Source.record_def linkB

example : clientA.funcs.find? (·.name == popName) ≠ some Source.push := by
  rw [Source.pop_def linkA]
  intro h
  have wrong := congrArg Func.name (Option.some.inj h)
  exact (by decide : popName ≠ pushName) wrong

example (s : Site) (q : Buffer Int) (h : Ready m s q) :
    m.member (.loc s.loc) Field.head.id ≠ .ok (.loc (Field.count.addr s)) := by
  rw [h.layout.member]
  intro bad
  exact Field.apart s (by decide : Field.head ≠ Field.count)
    (congrArg Addr.block (Value.loc.inj (Except.ok.inj bad)))

example (s : Site) (q : Buffer Int) (h : Ready m s q) (x : Int) :
    Ready (Theseus.Logic.Indexed.put m (Field.count.addr s) (Field.count.image s q)
      (.num ↑(q.count + 1))) s (q.append x) := by
  exact h.write (r := q.append x) .count (by intro f ne; cases f <;> first | rfl | contradiction)
