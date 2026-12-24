import Theseus.LedgerCall

open Theseus

private def prog : Program := { funcs := [] }
private def site : Info := ⟨.ptr .void, .prvalue, "copy"⟩
private def dst : Addr := ⟨1, 0⟩
private def src : Addr := ⟨2, 0⟩
private def byte (v : Int) : Block :=
  { storage := .auto, ty := some .uchar, size := 1, fill := .num v, cells := {} }
private def mem : Memory := { blocks := #[none, some (byte 0), some (byte 42)] }

-- Even a valid copy cannot stand in for a constructor or destructor entry.
example (setup k : Code) (vs : Stack) :
    enterFunction prog memcpyTarget [.ptr dst, .ptr src, .num 1] k vs mem setup =
      .error (.unsupported s!"missing function {memcpyTarget}") := rfl

-- A direct call writes the byte, keeps the caller's scopes and returns dst.
example (k : Code) (vs : Stack) :
    invoke prog site memcpyTarget [0, 1, 2] k (.num 1 :: .ptr src :: .ptr dst :: vs) mem =
      .live k (.ptr dst :: vs) { mem with blocks :=
        #[none, some { byte 0 with cells := (byte 0).cells.insert 0 (.num 42) }, some (byte 42)] } := rfl

example (k : Code) (vs : Stack) :
    invoke prog site memcpyTarget [0, 1, 2] k (.num 1 :: .ptr dst :: .ptr dst :: vs) mem =
      .final (.fault (.ub "copy: overlapping std::memcpy ranges")) := rfl

-- Program lookup takes precedence even for a synthetic name.
example (k : Code) (vs : Stack) :
    invoke { funcs := [⟨memcpyTarget, [], .void, .skip, false⟩] } site memcpyTarget [] k vs mem =
      .live (.exec .skip :: .endCall memcpyTarget .void :: k) vs mem.enter := rfl

#print axioms Theseus.Ledger.caller
