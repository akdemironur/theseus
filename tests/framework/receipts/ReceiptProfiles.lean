import Theseus.Framework.ReceiptFile

/-! Closed-world candidate identities for the two predeclared edits.
    The paths name the inputs in the source bundle. Typed validation
    checks the actual terms, selected sites and full application data. -/
namespace ReceiptCases
open Theseus.Framework.Revalidate

def common : List String :=
  ["lean-toolchain","lake-manifest.json","Theseus.Semantics","Theseus.Framework.Revalidate",
   "Theseus.Framework.Receipt","Theseus.Framework.ReceiptFile","x86_64-pc-linux-gnu",
   "-std=c++20","-pedantic-errors","-ffp-contract=off","propext","Classical.choice","Quot.sound"]

def count : Profile :=
  ⟨"Pair.a/9/hit_count/miss","annotated",
    ["examples/deterministic/a/accumulator.hpp","examples/deterministic/count.hpp",
     "examples/deterministic/accumulation.hpp"],
    ["s:Site","m:Memory","i:Nat","n:Int","x:Int","y:Int","c:Block","b:Block"],
    ["Count.Readable.compare","Count.Cursor.advance"],
    ["1.1.0.0","1.1.0.2","1.1.1.0","Ready","Cursor","Counter","Bounds","Changes/0"],
    common ++ ["A","Count","Count.Replay.policy","Count.Replay.law","Count.Replay.world"]⟩

def reset : Profile :=
  ⟨"Pair.b/4/OwnerCell.reset/null","annotated",
    ["examples/deterministic/b/owner.hpp"],
    ["m:Memory","s:Unique.Site","x:Unique.Holding"],
    ["OwnerReset.Nested.enter","OwnerReset.Nested.body","OwnerReset.Nested.teardown"],
    ["0.0.0","0.0.1","Supports","Transfer","tickets","frame","word","slots/7"],
    common ++ ["B","OwnerDestroy","Reset","Replace","OwnerReset.Replay.cfg",
      "OwnerReset.Replay.law","OwnerReset.Replay.world"]⟩

end ReceiptCases
