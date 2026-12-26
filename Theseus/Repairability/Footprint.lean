import Theseus.Repairability.Call

namespace Theseus.Repairability

/-- Cells relative to a pointer or reference argument. Offsets and counts
are measured in elements. Argument indices follow declaration order. -/
structure Region where
  arg : Nat
  offset : Int := 0
  count : Nat := 1
  read : Bool := true
  write : Bool := false
  deriving Repr

/-- In relative mode, shifting all arguments within an allocation does not
reveal their absolute indices. Raw mode also reveals allocation numbers. -/
structure Footprint where
  regions : List Region := []
  raw : Bool := false
  deriving Repr

namespace Footprint

private def address : Value → Option Addr
  | .ptr a | .loc a => some a
  | _ => none

private def phaseCode : Phase → Int
  | .reserved => 0
  | .constructing => 1
  | .live => 2
  | .destroying => 3
  | .ended => 4

/-- Tagged encodings distinguish integers, nulls, pointers and references.
The first argument in the same allocation is a canonical alias identifier.
The generation and phase are model observations, not hidden memory reads. -/
private def argument (c : Call) (raw : Bool) (v : Value) : Option (List Int) := do
  if let .num n := v then return [0,n]
  let a ← address v
  if a == .null then
    guard (v == .ptr .null)
    return [1]
  let b ← (c.mem.storageAt a).toOption
  let ref := v == .loc a
  guard (a.index < b.size || (!ref && a.index == b.size))
  let (id, delta) ← if raw then some (a.block, (a.index : Int)) else
    c.args.zipIdx.findSome? fun (x,i) => do
      let first ← address x
      guard (first.block == a.block)
      return (i, (a.index : Int) - first.index)
  return [if ref then 3 else 2, id, delta, b.generation, phaseCode b.phase]

private def integral (b : Block) : Option Ty := do
  guard (b.elements.isNone && b.fields.isEmpty && b.variants.isNone)
  let ty ← b.ty
  match ty with
  | .uchar | .int | .uint | .long | .ulong | .bool => some ty
  | _ => none

/-- The region is rooted at an explicit argument. No unrestricted
scan of the caller’s frame is permitted. Only integral cells are admitted. Write-only cells may be uninitialized. -/
private def region (c : Call) (r : Region) : Option (List Int × List Addr) := do
  guard (r.read || r.write)
  let base ← address (← c.args[r.arg]?)
  let .ptr a ← (c.mem.offset (.ptr base) r.offset).toOption | none
  if r.count == 0 then return ([],[])
  let b ← (c.mem.element a).toOption
  let _ ← integral b
  guard (a.index + r.count ≤ b.size)
  let cells := (List.range r.count).map fun j => {a with index := a.index + j}
  guard (cells.all fun p => (Memory.accessFault b p.index).isNone)
  let data ← if r.read then cells.mapM fun p => do
      let .num n ← (c.mem.load (.loc p)).toOption | none
      return n
    else some []
  return (data, if r.write then cells else [])

private def inspect (fp : Footprint) (c : Call) : Option (List Int × List Addr) := do
  let args ← c.args.mapM (argument c fp.raw)
  let parts ← fp.regions.mapM (region c)
  return (args.flatten ++ parts.flatMap Prod.fst, (parts.flatMap Prod.snd).eraseDups)

def observe (fp : Footprint) (c : Call) : Option (List Int) :=
  (fp.inspect c).map Prod.fst

def writable (fp : Footprint) (c : Call) : Option (List Addr) :=
  (fp.inspect c).map Prod.snd

/-- Execute already selected stores, rejecting missing or extra values. -/
def stores (m : Memory) : List Addr → List Int → Option Memory
  | [], [] => some m
  | a :: addrs, v :: values => do
    let ty ← integral (← (m.element a).toOption)
    guard (convert ty v == .num v)
    let _ ← (m.modifiable (.loc a)).toOption
    let next ← (m.write (.loc a) (.num v)).toOption
    stores next addrs values
  | _, _ => none

/-- Final contents are given once per distinct writable cell, in order of
first appearance. The only post-state changes are checked integral stores.
No new block or callee-private pointer can be returned through this channel. -/
def update (fp : Footprint) (c : Call) (values : List Int) : Option Memory := do
  let addrs ← fp.writable c
  stores c.mem addrs values

def lens (fp : Footprint) (names : List String) : Lens := fun s => do
  let c ← callAt names s
  let obs ← fp.observe c
  return ((c.name,obs), fun a => do
    let mem ← fp.update c a.2
    return ({ c with mem } : Call).resume a.1)

end Footprint
end Theseus.Repairability
