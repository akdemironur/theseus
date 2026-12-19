import Theseus.Syntax

/-! Kernel-level linkage between a translated header and an executable
translation unit. A header contains no global initialization. Its definitions
come first, including the complete bodies and record layouts. Clients can
add declarations but cannot fix up or shadow these definitions. -/

namespace Theseus.Header

structure Linked (header executable : Program) : Prop where
  funcs : header.funcs = executable.funcs.take header.funcs.length
  records : header.records = executable.records.take header.records.length
  constants : header.funcs.all (fun f =>
    header.constantFns.contains f.name == executable.constantFns.contains f.name) = true
  uniqueFuncs : (executable.funcs.map Func.name).Nodup
  uniqueRecords : (executable.records.map Record.name).Nodup
  noGlobals : header.moduleLink = none
  noModule : executable.moduleLink = none
  library : header.funcs.any (·.name == "main") = false
  main : executable.funcs.any (·.name == "main") = true

namespace Linked

private theorem find {α : Type} {xs ys : List α} {pred : α → Bool} {value : α}
    (before : xs = ys.take xs.length) (found : xs.find? pred = some value) :
    ys.find? pred = some value := by
  obtain ⟨tail, rfl⟩ := List.prefix_iff_eq_take.mpr before
  rw [List.find?_append, found]
  rfl

variable {h p : Program} {name : String} {fn : Func} {cls : Record}

/-- The machine's call rule sees exactly the same function, including
parameters, exception specification and executable statements. -/
theorem function (link : Linked h p)
    (found : h.funcs.find? (·.name == name) = some fn) :
    p.funcs.find? (·.name == name) = some fn :=
  find link.funcs found

/-- The machine's class lookup preserves fields, declaration order,
destruction and virtual dispatch metadata. -/
theorem record (link : Linked h p)
    (found : h.records.find? (·.name == name) = some cls) :
    p.records.find? (·.name == name) = some cls :=
  find link.records found

theorem constant (link : Linked h p)
    (found : h.funcs.find? (·.name == name) = some fn) :
    h.constantFns.contains name = p.constantFns.contains name := by
  have hname := List.find?_some found
  have hv : fn.name = name := eq_of_beq hname
  rw [← hv]
  exact eq_of_beq (List.all_eq_true.mp link.constants fn (List.mem_of_find?_eq_some found))

end Linked
end Theseus.Header
