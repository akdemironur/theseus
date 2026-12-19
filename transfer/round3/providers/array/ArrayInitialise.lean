import ArrayStart

namespace Transfer.Array.Fresh
open Theseus Theseus.Framework Theseus.Framework.Automatic Theseus.Library
open Logic Logic.Indexed

variable (f : Fresh) {p : Program} {i : Info} {k : Code} {vs : Stack}

def working (n : Nat) (cells : Raw) : Block :=
  {f.blank with phase := .constructing, scalarPrefix := some n, cells}

def first : Raw := (∅ : Raw).insert 0 (.num 0)
def second : Raw := first.insert 1 (.num 0)
def zeros : Raw := second.filter (fun j _ => j < 2)
def complete := member f.bs.size zeros

theorem stored (b : Block) : (f.active b).blocks[f.array.block]? = some (some b) := by
  simp only [active,Method.frame,Method.Arg.attach,storage,array,OneField.Site.field,site,item,
    _root_.Array.getElem?_push,_root_.Array.size_push]
  repeat' first | rfl | omega | split

theorem overwrite (b c : Block) :
    {(f.active b) with blocks := (f.active b).blocks.setIfInBounds f.array.block (some c)}
      = f.active c := by
  simp [active,Method.frame,Method.Arg.attach,storage,array,OneField.Site.field,site,item,
    _root_.Array.setIfInBounds,_root_.Array.set_push,Nat.add_assoc]

theorem receiver (b : Block) : Method.Direct (f.active b) f.loc f.header shape.name :=
    (f.direct b).transport (Method.prior (cls := shape.name) (a := f.loc) (arg := .none)
      (_root_.Array.getElem?_eq_some_iff.mp (f.direct b).present).choose) f.rt

theorem owner (b : Block) : fieldOwner (f.active b) none = .ok (.loc f.loc) := by
  have receiver : ∃ d, (f.active b).lookup "this" = .ok (.loc d) ∧
      (f.active b).load (.loc d) = .ok (.ptr f.loc) :=
    Method.receiver (m := f.storage b) (cls := shape.name) (a := f.loc) (arg := .none)
      trivial (by simp [storage])
  obtain ⟨d,lookup,read⟩ := receiver
  simp only [fieldOwner,lookup,read,Memory.deref,(f.receiver b).element,Bind.bind,Except.bind]
  rfl

theorem arrayMember (ph : Phase) (n : Option Nat) (cells : Raw) :
    (f.active {f.blank with phase := ph, scalarPrefix := n, cells}).arrayMember (.loc f.loc) field
      = .ok f.array := by
  let b := {f.blank with phase := ph, scalarPrefix := n, cells}
  have selected : (f.active b).member (.loc f.loc) key = .ok (.loc f.array) :=
    (f.receiver b).member (f := ⟨key,false,f.array,0⟩) rfl rfl
  change (f.active b).arrayMember (.loc f.loc) field = _
  simp only [Memory.arrayMember,field,selected,Memory.storageAt,f.stored,
    show f.array.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte,Bind.bind,Except.bind]
  rfl

theorem beginArray :
    (f.active f.blank).beginArray f.array (.array .int 2) = .ok (f.active (f.working 0 ∅)) := by
  simp only [Memory.beginArray,Memory.storageAt,f.stored,
    show f.array.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte,Bind.bind,Except.bind]
  exact congrArg Except.ok (f.overwrite f.blank (f.working 0 ∅))

/-- Apply the next initializer at its tracked index. The two stores advance
the same member block without changing the active receiver. -/
theorem advance (n : Nat) (cells : Raw) (lt : n < 2) :
    (f.active (f.working n cells)).initItem {f.array with index := n} (.num 0) =
      .ok (f.active (f.working (n+1) (cells.insert n (.num 0)))) := by
  rw [Memory.initItem_prefix (a := {f.array with index := n}) (k := n) (Nat.succ_ne_zero _) (f.stored (f.working n cells)) lt rfl, ite_eq_left rfl]
  exact congrArg Except.ok
    (f.overwrite (f.working n cells) (f.working (n+1) (cells.insert n (.num 0))))

theorem finishArray :
    (f.active (f.working 2 second)).fillScalarTail f.array 2 (.num 0) =
      .ok (f.active f.complete) := by
  simp only [Memory.fillScalarTail,Memory.storageAt,f.stored,
    show f.array.block ≠ 0 from Nat.succ_ne_zero _,↓reduceIte,Bind.bind,Except.bind]
  exact congrArg Except.ok (f.overwrite (f.working 2 second) f.complete)

theorem save {m out : Memory} {a : Addr} (eq : m.initItem a (.num 0) = .ok out) :
    To p (.live (.storeItem i a :: k) (.num 0 :: vs) m) (.live k vs out) := by
  refine Segment.one ?_ rfl
  change [storeItem i a k (.num 0 :: vs) m] = _
  simp only [storeItem,pop,eq,Bind.bind,Except.bind]
  rfl

theorem initArray {u v : Expr}
    (h1 : Eval p u (f.active (f.working 0 ∅)) (.num 0) (f.active (f.working 0 ∅)))
    (h2 : Eval p v (f.active (f.working 1 first)) (.num 0) (f.active (f.working 1 first))) :
    Exec p (.fieldInit field (.initList i [u,v])) (f.active f.blank) (f.active f.complete) := by
  intro k vs
  refine To.step (u := .live (.evalField none field (.initList i [u,v]) :: k) vs (f.active f.blank))
    rfl rfl ?_
  refine To.step (u := .live (.scalarMember i none field [u,v] :: k) vs (f.active (f.working 0 ∅)))
    ?_ rfl ?_
  · change [evalField none field (.initList i [u,v]) k vs (f.active f.blank)] = _
    have ok : (f.active f.blank).arrayMember (.loc f.loc) field = .ok f.array :=
      f.arrayMember .reserved none ∅
    simp only [evalField,startField,f.owner,ok,show field.ty = Ty.array .int 2 from rfl,
      f.beginArray,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (scalarItems i f.array .int 0 [u,v] k) vs (f.active (f.working 0 ∅)))
    ?_ rfl ?_
  · let m := f.active (f.working 0 ∅)
    have ok : m.arrayMember (.loc f.loc) field = .ok f.array :=
      f.arrayMember .constructing (some 0) ∅
    change [resolveMember i (fun a ty _ => .live (scalarItems i a ty 0 [u,v] k) vs m)
      (memberDestination m none field 2 false)] = _
    have self : fieldOwner m none = .ok (.loc f.loc) := f.owner _
    simp only [memberDestination,show field.ty = Ty.array .int 2 from rfl,
      self,ok,Bind.bind,Except.bind]
    rfl
  simp only [scalarItems]
  refine (h1 _ _).trans ((save (f.advance 0 ∅ (by decide))).trans ((h2 _ _).trans
    ((save (f.advance 1 first (by decide))).trans ?_)))
  refine Segment.one ?_ rfl
  change [finishTail i f.array 2 (.num 0) k vs (f.active (f.working 2 second))] = _
  simp only [finishTail,f.finishArray]

theorem body : Exec p initialise.fn.body (f.active f.blank) (f.active f.complete) := by
  apply Exec.seq (m' := f.active f.complete)
  · apply f.initArray <;> exact Eval.lit
  · exact fun _ _ => Arguments.block.trans (To.leave rfl)

end Transfer.Array.Fresh
