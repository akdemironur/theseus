import Theseus.Framework.InvokeStore
import Theseus.Library.Queue.Mutation
import Theseus.Library.QueueArithmetic

/-! A circular-buffer view. Projection, list, arithmetic and spatial
lemmas are independent of every selected function and call site. -/
noncomputable section
namespace InvokeCases
open Theseus Theseus.Framework Theseus.Logic Theseus.Logic.Indexed
open Theseus.Library Theseus.Library.Queue Theseus.Library.Circular Iris Iris.BI
local bi (IProp CppGF)

private def state (s : Site) (g n : Nat) : Model (concrete.obj s g n) (Circular.Buffer Int) where
  relates q xs := Represents q n xs
  valid m q := Ready m s q
  resources γ q := iprop(fields γ s q ∗ slice γ s.base g q.cells ∗ storage γ s)
  openState _ _ := .rfl
  closeState := by
    intro γ xs q matchQ
    change _ ⊢ representation s g n γ xs
    unfold representation
    iintro H
    iexists q
    iframe
    ipureintro
    exact matchQ
  recover := by
    intro γ m q live
    change Live s n m at live
    iintro ⟨H,F,_⟩
    iapply fields.ready live.layout $$ [$H $F]

private theorem direct {m : Memory} {s : Site} {q : Circular.Buffer Int}
    (h : Ready m s q) : Method.Direct m s.loc s.header cls :=
  ⟨by have := h.layout.borrowed; change s.root ≠ 0; omega,
    h.layout.header,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,h.runtime⟩

private def atField (s : Site) (q : Circular.Buffer Int) (m : Memory)
    (a : Method.Arg) (f : Field) :=
  Located m cls s.loc a f.id (f.addr s) (f.image s q) 0 f.ty (f.value s q)

private theorem slots {m : Memory} {s : Site} {q : Circular.Buffer Int} {a : Method.Arg}
    (h : Ready m s q) (name : a.distinct) (f : Field) : atField s q m a f := by
  refine ⟨ReceiverField.inside (direct h) (member := f.binding s) ?_ rfl name,
    h.fields f,by cases f <;> intro e <;> cases e⟩
  cases f <;> rfl

def circular (s : Site) (g n : Nat) (xs : List Int) (x : Int) :
    Invoke.Store (concrete.obj s g n) (Circular.Buffer Int) xs x (xs ++ [x])
      (pushWrites s n xs) (xs.length < n) where
  model := state s g n
  cls := cls
  header := s.header
  exposed q m a := atField s q m a .data ∧ atField s q m a .capacity ∧
    atField s q m a .head ∧ atField s q m a .count
  direct := direct
  fields h name := ⟨slots h name _,slots h name _,slots h name _,slots h name _⟩
  preserve := by
    intro m live k
    change Live s n m at live
    exact live.frame (Changes.holes m k (fun _ => False)) (by simp)
  arithmetic q :=
    n ≤ 1073741824 ∧
    integerOp .int "+" q.head q.count = .ok (.num ↑(q.head + q.count)) ∧
    integerOp .int "%" ↑(q.head + q.count) q.capacity =
      .ok (.num (slot q.capacity q.head q.count)) ∧
    slot q.capacity q.head q.count < q.cells.length ∧
    integerOp .int "+" q.count 1 = .ok (.num ↑(q.count + 1))
  compute := by
    intro m q live rep room
    exact ⟨Live.limit live,Represents.push_arithmetic rep (Live.limit live) room⟩
  access m q b :=
    let i := slot q.capacity q.head q.count
    b.elements = none ∧ q.cells[i]? = some (q.cells[i]?.getD 0) ∧
    Slot m (s.cell i) b g .int .live (.num (q.cells[i]?.getD 0))
  inspect := by
    intro m q γ live rep room
    change Live s n m at live
    obtain ⟨b,hb,_,scalar,_⟩ := live.range.allocated
    have index := (Represents.push_arithmetic rep live.limit room).2.2.1
    have read := List.getElem?_eq_getElem index
    dsimp only [state]
    iintro ⟨W,-,A,-⟩
    ihave %cell := slice.atBlock read hb $$ [$W $A]
    ipureintro
    refine ⟨b,scalar,?_⟩
    simp only [read,Option.getD_some]
    exact ⟨trivial,cell⟩
  middle m q b := fill m s q b x
  inFrame h b := Ready.filled h b x
  out m q b := pushAfter m s q b x
  fresh q := q.append x
  matching h room := Represents.append h room x
  change := by
    rintro m q b live ready room ⟨_,read,cell⟩
    change Live s n m at live
    change Ready m s q at ready
    have effects := push_changes ready room cell x
    refine ⟨⟨(ready.pushed b x).layout,effects.range live.range,live.limit⟩,effects,?_⟩
    intro γ
    dsimp only [state]
    iintro ⟨W,H,A,S⟩
    imod push_update ready read cell x $$ [$W $H $A] with ⟨W,H,A⟩
    imodintro
    iframe

end InvokeCases
