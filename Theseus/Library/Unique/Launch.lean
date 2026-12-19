import Theseus.Library.Unique.Construction
import Theseus.Library.Initializer

/-! Constructor entry shares the ordinary method frame. A receiver may
designate a constructing object while its data member is still reserved. -/

namespace Theseus.Library.Unique.Fresh
open Logic

variable {p : Program} {f : Fresh} {m : Memory} {arg : Method.Arg} {fn : String}
  {i : Info} {k : Code} {vs stack : Stack} {order : List Nat} {e : Expr}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register dtorName (.loc f.loc) :: .initLocal i f.binding f.loc :: k

def returnTo (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .endCall fn .void :: .barrier :: .drop :: f.next i k

def fieldTail (f : Fresh) (i : Info) (fn : String) (k : Code) : Code :=
  .exec (.block []) :: f.returnTo i fn k

theorem launch (link : Header.Linked library p) (h : Pending f m) (type : i.ty = ty)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,.void,Source.ctor e,true⟩)
    (name : fn = emptyName ∨ fn = adoptName ∨ fn = moveName)
    (hd : gather order stack = (arg.values,vs)) (valid : arg.valid (f.started m))
    (room : m.blocks.size + 1 + arg.cost ≤ 2^31) :
    To p (.live (.construct i fn order :: .initLocal i f.binding f.loc :: k) stack m)
      (.live (.exec (.fieldInit Source.data e) :: f.fieldTail i fn k) vs
        (Method.frame cls f.loc arg (f.started m))) := by
  have elem : (f.started m).element f.loc = .ok (f.building m) :=
    h.stage_element _
  have clsName : (f.started m).recordName (.ptr f.loc) = .ok cls := by
    simp only [Memory.recordName,Memory.receiver,Memory.deref,Memory.recordAt,elem,
      Bind.bind,Except.bind,Pure.pure,Except.pure,show (f.building m).elements = none from rfl]
    rfl
  have address : (f.started m).address (.loc f.loc) = .ok (.ptr f.loc) := by
    simp only [Memory.address,elem,Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  have body : constructorBody p i fn Source.record (.loc f.loc) arg.values
      vs (f.next i k) (f.started m) =
      .ok (.live (.exec (Source.ctor e) :: f.returnTo i fn k) vs
        (Method.frame cls f.loc arg (f.started m))) := by
    have enter := Method.enterFunction_eq (cls := cls) (a := f.loc) (arg := arg) (m := f.started m)
      (k := .drop :: f.next i k) (setup := []) (vs := vs) defn h.runtime
      (by rw [Pending.started_size]; exact room) valid clsName
    rcases name with rfl | rfl | rfl
    all_goals
      simp only [constructorBody,show rowSetup i (.loc f.loc) Source.record.fields (f.started m) =
        .ok [] from rfl,address,Bind.bind,Except.bind]
      exact enter
  refine To.step (u := .live (.exec (Source.ctor e) :: f.returnTo i fn k) vs
      (Method.frame cls f.loc arg (f.started m))) ?_ rfl Arguments.seq
  change [constructObject p i fn order (.initLocal i f.binding f.loc :: k) stack m false] = _
  unfold constructObject
  rw [type]
  unfold ty
  simp only [Source.record_def link,hd]
  change [checked i ((m.beginRecord Source.record.fields (some ty) p.records none
    none false (some f.loc)).bind (fun result => constructorBody p i fn Source.record
      result.2 arg.values vs (.register dtorName result.2 ::
        .initLocal i f.binding f.loc :: k) result.1))] = _
  rw [h.beginRecord (by omega)]
  exact congrArg (fun result => [checked i result]) body

end Theseus.Library.Unique.Fresh
