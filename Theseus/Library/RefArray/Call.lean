import Theseus.Library.DelayedLocal
import Theseus.Library.RefArray.Operands

/-! Call and temporary storage for the generic exchange. The function
binds a reference without copying the array. One saved pointer precedes
the retired slots from the four nested calls. -/
namespace Theseus.Library.RefArray.Call
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {d : Template} {δ : Symbols} {p : Program}
  {a u : Addr} {n : Nat} {b c : Block} {g : Nat} {t : Ty} {v w : Value}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}

def params (m : Memory) (s : Site) (δ : Symbols) : Memory :=
  ⟨m.blocks,{names := [(δ.arg,s.loc)]} :: m.scopes⟩

def stage (m : Memory) (s : Site) (δ : Symbols) (b : Block) (n : Nat) :=
  Method.padded (PointerLocal.place (params m s δ) δ.tmp b) n

def temp (d : Template) (δ : Symbols) (u : Addr) := PointerLocal.filled δ.tmp d.type u

def entry (d : Template) (δ : Symbols) (k : Code) : Code :=
  .exec (Source.save d δ) :: .exec (.eval (Source.first d δ)) ::
  .exec (.eval (Source.last d δ)) :: .leave :: .endCall d.exchangeFn .void :: k

theorem launch (h : Layout m d s) (fresh : δ.Fresh)
    (code : p.funcs.find? (·.name == d.exchangeFn) = some (Source.exchange d δ))
    (hd : gather order stack = ([.loc s.loc],vs)) :
    To p (.live (.invoke i d.exchangeFn order :: k) stack m)
      (.live (entry d δ k) vs (params m s δ).enter) := by
  have hm : isMethod p d.exchangeFn = false := by
    simp [isMethod,d.exchange_direct,code,Source.exchange,fresh.arg]
  have runtime : m.inConstant = false := by simp [Memory.inConstant,h.runtime]
  obtain ⟨b,obj,_⟩ := h.root
  have bind : bindParam m.enter ⟨δ.arg,d.ty,true⟩ (.loc s.loc) = .ok (params m s δ) := by
    have live : m.enter.element s.loc = .ok b := obj.element
    simp [bindParam,Memory.bind,live,Bind.bind,Except.bind]
    rfl
  refine To.step (u := .live (.exec (Source.exchange d δ).body ::
    .endCall d.exchangeFn .void :: k) vs (params m s δ)) ?_ rfl ?_
  · change [(dispatch p (.invoke i d.exchangeFn order) k stack m).2] = _
    simp only [dispatch,d.exchange_direct,Bool.false_eq_true,ite_false,invoke,hd,hm]
    simp [enterFunction,code,Source.exchange,runtime,fresh.arg,List.foldlM,bind,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
    rfl
  exact Arguments.block

theorem finish :
    To p (.live (.leave :: .endCall d.exchangeFn .void :: k) vs (stage m s δ (temp d δ u) n))
      (.live k (.unit :: vs) (Method.padded m (n+1))) := by
  refine PointerLocal.delayed_leave.trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs)
    (Method.padded (params m s δ) (n+1))) rfl rfl ?_
  exact Arguments.leave rfl

theorem argument (fresh : δ.Fresh) : (stage m s δ b n).lookup δ.arg = .ok (.loc s.loc) := by
  simp [stage,Method.padded,PointerLocal.place,params,Memory.lookup,List.findSome?,List.lookup,
    beq_eq_false_iff_ne.mpr (Ne.symm fresh.tmp)]
  rfl

theorem stage_size : (stage m s δ b n).blocks.size = m.blocks.size + 1 + n := by
  simp [stage,Method.padded_size,PointerLocal.place,params]

theorem placed (h : Layout m d s) : Layout (stage m s δ b n) d s := by
  have param : Layout (params m s δ) d s := h.transport (fun _ _ => rfl) h.runtime
  exact (param.transport (fun _ lt => PointerLocal.prior δ.tmp b lt)
    (PointerLocal.runtime δ.tmp b param.runtime)).pad

theorem cell (h : Slot m a c g t .live v) : Slot (stage m s δ b n) a c g t .live v := by
  have param : Slot (params m s δ) a c g t .live v := h.transport rfl h.runtime
  exact Method.slot_pad (PointerLocal.slot _ _ param)

theorem commute (h : Slot m a c g t .live v) :
    put (stage m s δ b n) a c w = stage (put m a c w) s δ b n := by
  have param : Slot (params m s δ) a c g t .live v := h.transport rfl h.runtime
  unfold stage
  rw [Method.put_pad (PointerLocal.slot _ _ param),PointerLocal.commute _ _ _ param]
  rfl

theorem pad {more : Nat} :
    Method.padded (stage m s δ b n) more = stage m s δ b (n+more) := Method.padded_add

end Theseus.Library.RefArray.Call
