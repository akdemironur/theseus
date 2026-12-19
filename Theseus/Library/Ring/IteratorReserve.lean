import Theseus.Library.Ring.IteratorLayout

/-! Resolve the actual named or materialized return destination before
claiming its two direct member slots. The method receiver remains in
its own scope until the third promotion. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed
variable (f : IteratorResult) (a : Addr)

def overhead : Nat := match f.dest with | .past _ => 1 | _ => 0

def arguments : Memory :=
  Method.padded (Method.body ringName a .none f.initial).enter f.overhead

def slot : Option Addr :=
  match f.dest with | .named _ => some f.site.loc | _ => none

def inner : Scope := match f.dest with | .named _ => f.launchScope | _ => {}

def claimed : Memory :=
  ⟨(f.arguments a).blocks,f.inner :: f.outer⟩

def raw : Memory :=
  ⟨f.pair (some (Method.self ringName a)) f.reserved,f.inner :: f.outer⟩

def limit := f.bs.size + f.dest.cost ≤ 2^31

theorem root_nz (nz : f.bs.size ≠ 0) : f.site.loc.block ≠ 0 := by
  simp only [site,root]
  omega

theorem claim (i : Info) (k : Code) :
    returnStorage (f.arguments a) (.barrier :: f.destination i k) =
      .ok (f.claimed a,f.slot) := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest
  · simp [claimed,slot,caller,inner,launchScope,outer,params,arguments,initial,returnStorage,destination,constructionSite,
      Method.padded,Method.body,Method.frame,Memory.enter,Destination.binding,root,site,
      Pure.pure,Except.pure]
    try rfl
  · rfl
  · rename_i qualified
    cases qualified <;> rfl

theorem held :
    (f.claimed a).retainedMember? f.slot = none := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest
  · simp [Memory.retainedMember?,slot,site,root,claimed,arguments,overhead,
      Method.padded,Object.holes,Method.body,Memory.enter,Method.frame,
      Method.Arg.attach,initial,reserved,Array.getElem?_push]
  all_goals rfl

theorem raw_root :
    (f.raw a).blocks[f.site.loc.block]? = some (some f.reserved) := f.rootAt _ _

theorem raw_storage (nz : f.bs.size ≠ 0) :
    (f.raw a).storageAt f.site.loc = .ok f.reserved := by
  simp [Memory.storageAt,f.raw_root a,f.root_nz nz]

theorem raw_size : (f.raw a).blocks.size = f.start := f.pair_size _ _

theorem reserve_root (nz : f.bs.size ≠ 0) (budget : f.limit) :
    (match f.slot with
    | none => (f.claimed a).reserve .auto 1 [] .uninit (some (.record iteratorName))
    | some addr => do
      let b : Block ← (f.claimed a).element addr
      unless addr.index == 0 && b.phase == Phase.reserved && b.ty == some (Ty.record iteratorName) &&
          (b.storage == Storage.member || f.inner.owned.contains addr.block) do
        throw (Fault.unsupported "invalid class destination")
      pure (f.claimed a,addr)) = .ok (f.raw a,f.site.loc) := by
  rcases f with ⟨bs,rest,dest⟩
  cases dest with
  | named id =>
    let t : IteratorResult := ⟨bs,rest,.named id⟩
    change ((t.raw a).element t.site.loc).bind _ = _
    have elem : (t.raw a).element t.site.loc = .ok t.reserved := by
      simp only [Memory.element,t.raw_storage a nz]
      rfl
    simp only [elem,Except.bind]
    have owns : t.inner.owned.contains t.site.loc.block = true := by
      change [t.root].contains t.root = true
      simp
    have ok : (t.site.loc.index == 0 && t.reserved.phase == Phase.reserved &&
        t.reserved.ty == some (Ty.record iteratorName) && (t.reserved.storage == Storage.member ||
        t.inner.owned.contains t.site.loc.block)) = true := by rw [owns]; rfl
    rw [ite_eq_left ok]
    rfl
  | first | past _ =>
    simp [limit,Destination.cost] at budget
    simp (disch := omega) [slot,claimed,arguments,overhead,Method.padded,Object.holes,
      Method.body,Memory.enter,Method.frame,Method.Arg.attach,initial,before,
      Memory.reserve,Pure.pure,Except.pure]
    split
    · omega
    · rfl


variable {f a} {p : Program}

set_option maxHeartbeats 700000 in
theorem reserve (link : Header.Linked library p) (nz : f.bs.size ≠ 0) (budget : f.limit) :
    (f.claimed a).beginRecord Source.iteratorRecord.fields (some (.record iteratorName))
      p.records none none false f.slot = .ok (f.started a,.loc f.site.loc) := by
  have room : f.start + 5 ≤ 2^31 := f.cost ▸ budget
  let index := f.pending .ulong 0
  let parent := f.pending (.ptr (.record ringName)) 8
  let mid := Memory.mk ((f.raw a).blocks.push (some index)) (f.raw a).scopes
  have first : (f.raw a).reserveMember .ulong (f.root,0) 8 false = .ok (mid,f.site.index) := by
    have bound : ¬ (f.raw a).blocks.size ≥ 2^31 := by rw [f.raw_size]; omega
    simp [Memory.reserveMember,Memory.reserve,bound]
    rw [f.raw_size]
    rfl
  have second : mid.reserveMember (.ptr (.record ringName)) (f.root,8) 8 false =
      .ok (⟨mid.blocks.push (some parent),mid.scopes⟩,f.site.parent) := by
    have size : mid.blocks.size = f.start+1 := by simp [mid,raw_size]
    have bound : ¬ mid.blocks.size ≥ 2^31 := by omega
    simp [Memory.reserveMember,Memory.reserve,bound]
    rw [size]
    rfl
  rw [Memory.beginRecord,f.held]
  simp only [Memory.record,show (f.claimed a).scopes = f.inner :: f.outer by rfl,
    Bind.bind,Except.bind,Pure.pure,Except.pure,Source.iterator_shape link,
    Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  have obtainRoot := f.reserve_root a nz budget
  cases hs : f.slot
  case' none =>
    rw [hs] at obtainRoot
    simp only at obtainRoot
    rw [obtainRoot]
  case' some d =>
    rw [hs] at obtainRoot
    simp only [Bind.bind,Except.bind,Pure.pure,Except.pure] at obtainRoot
    cases elem : (f.claimed a).element d
    case error e => simp [elem] at obtainRoot
    case' ok b =>
      simp only [elem] at obtainRoot
      split at obtainRoot <;> try contradiction
      rename_i valid
      obtain ⟨h1,h2⟩ := Prod.mk.inj (Except.ok.inj obtainRoot)
      simp only [elem,valid,↓reduceIte]
      rw [h1,h2]
  all_goals simp only [f.raw_storage a nz,Source.iteratorRecord,List.zip_cons_cons,List.zip_nil_left,
    List.foldlM_cons,List.foldlM_nil,Bind.bind,Except.bind,Pure.pure,Except.pure,
    show f.site.loc.block = f.root by rfl,Source.indexField,Source.parentField,first,second,
    show Memory.isBaseSlot ⟨indexId,.ulong,false⟩ = false by decide +kernel,
    show Memory.isBaseSlot ⟨parentId,.ptr (.record ringName),false⟩ = false by decide +kernel,
    Bool.false_eq_true,↓reduceIte]
  all_goals rcases f with ⟨bs,rest,dest⟩
  all_goals cases dest <;> simp [slot] at hs
  all_goals simp [mid,raw,pair,root,inner,reserved,Array.setIfInBounds,
    Array.set_push,Nat.add_assoc]
  all_goals rfl

end Theseus.Library.Ring.IteratorResult
