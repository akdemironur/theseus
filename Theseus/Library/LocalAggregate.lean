import Theseus.Library.RecordLocal

/-! Direct list-initialization of a named local aggregate. The explicit
clauses run in declaration order, with registration only after the final
member has been initialized. -/
namespace Theseus.Library.LocalAggregate
open Logic

structure Site where
  bs : Array (Option Block)
  scope : Scope
  rest : List Scope
  id : String
  cls : String

namespace Site

def before (s : Site) : Memory := ⟨s.bs,s.scope :: s.rest⟩
def loc (s : Site) : Addr := ⟨s.bs.size,0⟩
def named (s : Site) : Scope := {s.scope with
  names := (s.id,s.loc) :: s.scope.names, owned := s.bs.size :: s.scope.owned}
def scheduled (s : Site) : Scope := Memory.schedule s.named s.loc ""
def reserved (s : Site) : Block :=
  {storage := .auto, size := 1, ty := some (.record s.cls), fill := .uninit, cells := ∅
   phase := .reserved, localDecl := some s.id}
def destination (s : Site) : Memory := ⟨s.bs.push (some s.reserved),s.named :: s.rest⟩
def binding (s : Site) := RecordLocal.binding s.id s.cls
def tail (s : Site) (i : Info) (k : Code) := Instr.initLocal i s.binding s.loc :: k
def object (s : Site) (fs : List Param) : Record := {name := s.cls, fields := fs}

variable {s : Site} {p : Program} {i : Info} {fs : List Param} {args : List Expr}
  {k : Code} {vs : Stack} {m mid out : Memory} {e : Expr} {v : Value} {t : Ty} {id : String}

theorem reserve (room : s.bs.size < 2^31) :
    s.before.reserveLocal s.binding = .ok (s.destination,s.loc) := by
  have limit : ¬2147483648 ≤ s.bs.size := Nat.not_le_of_lt room
  simp [Memory.reserveLocal,Memory.reserve,before,limit]
  rfl

theorem element (nz : s.bs.size ≠ 0) :
    s.destination.element s.loc = .ok s.reserved := by
  simp [Memory.element,Memory.storageAt,loc,nz,reserved,destination]

theorem storage (nz : s.bs.size ≠ 0) :
    s.destination.storageAt s.loc = .ok s.reserved := by
  simp [Memory.storageAt,loc,nz,destination]

theorem held : s.destination.retainedMember? (some s.loc) = none := by
  simp [Memory.retainedMember?,loc,destination,reserved]

theorem owned : (s.loc.index == 0 && s.reserved.phase == Phase.reserved &&
    s.reserved.ty == some (.record s.cls) && (s.reserved.storage == Storage.member ||
    s.named.owned.contains s.loc.block)) = true := by
  change (true && (some (Ty.record s.cls) == some (Ty.record s.cls)) &&
    (false || (s.bs.size :: s.scope.owned).contains s.bs.size)) = true
  simp
  change (s.cls == s.cls) = true
  simp

theorem start (room : s.bs.size < 2^31) (ty : i.ty = .record s.cls)
    (decl : p.records.find? (·.name == s.cls) = some (s.object fs))
    (prepare : s.destination.beginRecord fs (some (.record s.cls)) p.records none none false
      (some s.loc) = .ok (mid,.loc s.loc))
    (rows : rowSetup i (.loc s.loc) fs mid = .ok []) (full : args.length = fs.length) :
    To p (.live (.exec (.seq [.decl s.binding (.aggregate i .braces args)]) :: k) vs s.before)
      (.live (explicitElements (.loc s.loc) fs args ++ .register "" (.loc s.loc) ::
        s.tail i k) vs mid) := by
  refine Arguments.seq.trans ?_
  refine To.step (u := .live (.eval (.aggregate i .braces args) :: s.tail i k) vs s.destination)
    ?_ rfl ?_
  · change [startLocal s.binding (.aggregate i .braces args) k vs s.before] = _
    simp only [startLocal,show s.binding.isRef = false by rfl,
      show arrayType s.binding.ty = false by rfl,Bool.false_eq_true,↓reduceIte,reserve room]
    rfl
  have site : aggregateSite p i (s.tail i k) s.destination =
      .ok ⟨s.object fs,.loc s.loc,[],mid⟩ := by
    unfold aggregateSite
    rw [ty]
    simp only [decl,object,Bind.bind,Except.bind,Pure.pure,Except.pure]
    change (s.destination.beginRecord fs (some (.record s.cls)) p.records none none false
      (some s.loc)).bind _ = _
    rw [prepare]
    simp [rows,Except.bind]
  refine Segment.one ?_ rfl
  change [assembleAggregate i .braces args (s.tail i k) vs
    (aggregateSite p i (s.tail i k) s.destination)] = _
  simp [site,assembleAggregate,object,full]

theorem field (arg : Eval p e m v mid) (ty : Memory.scalarElement t = true)
    (simple : ∀ k vs, evalField (some (.loc s.loc)) ⟨id,t,false⟩ e k vs m =
      .live (.eval e :: .initField e.info (some (.loc s.loc)) ⟨id,t,false⟩ :: k) vs m)
    (write : mid.initField (.loc s.loc) ⟨id,t,false⟩ v = .ok out) :
    To p (.live (.evalField (some (.loc s.loc)) ⟨id,t,false⟩ e :: k) vs m)
      (.live k vs out) := by
  refine To.step (u := .live (.eval e ::
    .initField e.info (some (.loc s.loc)) ⟨id,t,false⟩ :: k) vs m)
    (congrArg (fun s => [s]) (simple k vs)) rfl ?_
  refine (arg _ _).trans (Segment.one ?_ ?_)
  · change [initializeField e.info (some (.loc s.loc)) ⟨id,t,false⟩ k (v :: vs) mid] = _
    simp [initializeField,pop,checked,fieldOwner,write,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · cases v <;> try rfl
    cases t <;> first | rfl | contradiction

theorem finish (publish : mid.onExit "" (.loc s.loc) = out)
    (live : out.phaseAt s.loc.block = some .live) :
    To p (.live (.register "" (.loc s.loc) :: s.tail i k) vs mid) (.live k vs out) := by
  refine To.step (u := .live (s.tail i k) (.loc s.loc :: vs) out) ?_ rfl (RecordLocal.finish live)
  exact congrArg (fun mem => [State.live (s.tail i k) (.loc s.loc :: vs) mem]) publish

end Site
end Theseus.Library.LocalAggregate
