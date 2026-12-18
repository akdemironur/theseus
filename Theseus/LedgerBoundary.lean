import Theseus.LedgerOrder
import Theseus.LedgerConstructor
import Theseus.LexicalCleanup

/-! From actual placement and commit instructions, recover the declaration,
the selected storage and the underlying flat or recursive transition. No
previously classified history or slot certificate is supplied. -/

namespace Theseus.Ledger
open Memory

variable {p : Program} {mode : Policy} {m out : Memory} {key : ClassKey} {i : Info}
  {k : Code} {vs : Stack} {id name : String} {e : Expr} {t : State}
  {b : Book} {op : ClassAction} {old : Block}

structure RetainedSlot (p : Program) (m out : Memory) (key : ClassKey)
    (old : Block) (op : ClassAction) : Prop where
  change : Lexical.Update p key m op out
  original : m.blocks[key.addr.block]? = some (some old)
  owner : ∃ r, ClassOwner p m key.id key.name key old r
  named : m.lookup key.id = .ok (.loc key.addr)
  scheduled : m.scheduled key.addr key.dtor = true
  scopes : out.scopes = m.scopes
  after : out.blocks[key.addr.block]? = some (some (classRoot key old op))
  aliases : ∀ x, out.lookup x = m.lookup x
  retained : out.scheduled key.addr key.dtor = true

structure Reservation (p : Program) (m out : Memory) (id name : String) (key : ClassKey)
    (old : Block) : Prop extends RetainedSlot p m out key old .reserve where
  selected : m.lookup id = .ok (.loc key.addr)
  type : key.name = name
  gap : TreeGap out key.addr
  fields : (ClassSlot p out key.id key.name key ∧
      ∀ j, ownsField old j = true → InactiveStorage out ⟨j,0⟩) ∨
    (∃ ids, NestedSlot p m key.id key.name key ids ∧
      NestedSlot p out key.id key.name key ids ∧ out.memberActions (.loc key.addr) = [] ∧
      ∀ j ∈ ids, TreeGap out ⟨j,0⟩ ∧ ∃ x y, m.blocks[j]? = some (some x) ∧
        out.blocks[j]? = some (some y) ∧ ResetBlock x y ∧ y.destructor = none)

structure Publication (p : Program) (m out : Memory) (key : ClassKey) (old : Block)
    : Prop extends RetainedSlot p m out key old .publish where
  phase : old.phase = .constructing
  kept : ∀ j, j ≠ key.addr.block → out.blocks[j]? = m.blocks[j]?
  fields : ClassSlot p out key.id key.name key ∨
    (∃ ids, NestedSlot p m key.id key.name key ids ∧
      NestedSlot p out key.id key.name key ids ∧
      ∀ j ∈ ids, ∃ x, out.blocks[j]? = some (some x) ∧ x.phase = .live ∧
        ∀ n, x.ty = some (.record n) → x.destructor.isSome = true)

private theorem no_error {f : Fault} (h : valid b (checked i (.error f)) = true) : False := by
  cases f <;> contradiction

private theorem changed {next : Memory → State} (h : ClassUpdate p i m key op next t)
    (ok : valid b t = true) :
    ∃ out, t = next out ∧ Lexical.Update p key m op out := by
  cases h with
  | changed slot move => exact ⟨_,rfl,.flat slot move⟩
  | failed => exact (no_error ok).elim
  | tree _ h =>
    cases h with
    | changed slot move => exact ⟨_,rfl,.nested slot move⟩
    | failed | stale => exact (no_error ok).elim

private theorem owner_of (h : Lexical.Update p key m op out) :
    ∃ old r, ClassOwner p m key.id key.name key old r := by
  cases h with
  | nested slot _ => cases slot with | owned owner _ => exact ⟨_,_,owner⟩
  | flat slot _ =>
    generalize key.id = x, key.name = n at slot ⊢
    cases slot with
    | localSlot named present defn rt nz ix kind decl ty size elem pos arr pre _ due =>
      exact ⟨_,_,.localSlot named present defn rt nz ix kind decl ty size elem pos arr pre due⟩

private theorem owner_info {r : Record} (h : ClassOwner p m id name key old r) :
    m.blocks[key.addr.block]? = some (some old) ∧ m.lookup id = .ok (.loc key.addr) ∧
      m.scheduled key.addr key.dtor = true ∧ old.elements = none := by
  cases h with
  | localSlot named present _ _ _ _ _ _ _ _ elem _ _ _ due =>
    exact ⟨present,named,due,elem⟩

private theorem retained_of (h : Lexical.Update p key m op out) :
    ∃ old, RetainedSlot p m out key old op := by
  obtain ⟨old,r,owner⟩ := owner_of h
  obtain ⟨atRoot,named,due,_⟩ := owner_info owner
  refine ⟨old,h,atRoot,⟨r,owner⟩,named,due,h.scopes,(h.image atRoot).2,?_,?_⟩
  · intro x; simp [lookup,h.scopes]
  · simpa only [Memory.scheduled,h.scopes] using due

private theorem reservation_of (h : Lexical.Update p key m .reserve out)
    (sel : m.lookup id = .ok (.loc key.addr)) (ty : key.name = name) :
    ∃ old, Reservation p m out id name key old := by
  obtain ⟨old,info⟩ := retained_of h
  refine ⟨old,?_⟩
  cases h with
  | flat slot move =>
    obtain ⟨⟨addr,read,write⟩,member,deny,fields⟩ := move.gap slot (.inl rfl)
    exact ⟨info,sel,ty,⟨addr,read,write,member,deny⟩,.inl ⟨move.slot slot,fun j => fields _ j info.original⟩⟩
  | nested slot move =>
    have new := move.slot slot
    have prev := slot
    cases slot with
    | owned owner shape =>
      obtain ⟨here,_,_,single⟩ := owner_info owner
      obtain ⟨root,others⟩ := move.gap owner shape (.inl rfl)
      refine ⟨info,sel,ty,root,.inr ⟨_,prev,new,move.no_actions here single shape (.inl rfl),?_⟩⟩
      intro j mem
      obtain ⟨x,y,hx,hy,reset,none,_⟩ := (move.reset here shape).2 j mem
      exact ⟨others j mem,x,y,hx,hy,reset,none⟩

private theorem publication_of (h : Lexical.Update p key m .publish out) :
    ∃ old, Publication p m out key old := by
  obtain ⟨old,info⟩ := retained_of h
  cases h with
  | flat slot move =>
    obtain ⟨phase,_,kept⟩ := move.publish info.original
    exact ⟨old,info,phase,kept,.inl (move.slot slot)⟩
  | nested slot move =>
    have new := move.slot slot
    have prev := slot
    cases slot with
    | owned owner shape =>
      obtain ⟨phase,_,kept,fields⟩ := move.publish info.original shape.not_mem
      exact ⟨old,info,phase,kept,.inr ⟨_,prev,new,fields⟩⟩


private theorem selection {next : ClassKey → State → Prop}
    (h : ClassSelection p i m id name next t) (ok : valid b t = true) :
    ∃ key, m.lookup id = .ok (.loc key.addr) ∧ key.name = name ∧ next key t ∧
      (ClassTarget p m id name key ∨ NestedTarget p m id name key) := by
  cases h with
  | found target go =>
    have under := target
    cases target with
    | bound sel slot =>
      refine ⟨_,sel,?_,go,.inl under⟩
      generalize ClassKey.id _ = x at slot
      cases slot; rfl
  | nested target go =>
    have under := target
    cases target with
    | bound link slot =>
      cases link with
      | named sel _ _ named =>
        cases slot with
        | owned owner fields =>
          cases owner with
          | localSlot orig =>
            rw [orig] at named; cases named
            exact ⟨_,sel,rfl,go,.inr under⟩
  | missing => exact (no_error ok).elim

/-- Recover the original local declaration through either spelling,
the existing registration, and the fresh generation. The gap includes
every ordinary slot. The continuation places all arguments before commit. -/
theorem placeClass (step : Step p mode (.live (.eval (.placeClass i id name e) :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ key out old, t = .live (.eval e :: .commitClass i key :: k) vs out ∧
      Reservation p m out id name key old ∧
      observe (.live (.eval (.placeClass i id name e) :: k) vs m) t =
        [.reserved key.addr (old.generation + 1)] := by
  cases step with
  | placeClass inner =>
    obtain ⟨key,sel,ty,go,_⟩ := selection inner ok
    obtain ⟨out,rfl,change⟩ := changed go ok
    obtain ⟨old,info⟩ := reservation_of change sel ty
    refine ⟨key,out,old,rfl,info,?_⟩
    change (match out.blocks[key.addr.block]? with
      | some (some x) =>
        if x.phase == Phase.reserved then [Event.reserved key.addr x.generation] else []
      | _ => []) = _
    rw [info.after]
    rfl

/-- Commit checks the original slot again. In the nested case
all descendants have completed, and every record has transferred its
destructor. No field address or payload changes in this step. -/
theorem commitClass (step : Step p mode (.live (.commitClass i key :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ out old, t = .live k (.ptr key.addr :: vs) out ∧ Publication p m out key old ∧
      observe (.live (.commitClass i key :: k) vs m) t = [.published key.addr old.generation] := by
  cases step with
  | commitClass inner =>
    obtain ⟨out,rfl,change⟩ := changed inner ok
    obtain ⟨old,info⟩ := publication_of change
    refine ⟨out,old,rfl,info,?_⟩
    change (match out.blocks[key.addr.block]? with
      | some (some x) =>
        if x.phase == Phase.live then [Event.published key.addr x.generation] else []
      | _ => []) = _
    rw [info.after]
    rfl


structure Retirement (p : Program) (m out : Memory) (key : ClassKey) (old : Block)
    (loc : String) : Prop extends RetainedSlot p m out key old (.retire loc) where
  phase : old.phase = .reserved ∨ old.phase = .constructing ∨ old.phase = .destroying
  gap : TreeGap out key.addr
  fields : (ClassSlot p out key.id key.name key ∧
      ∀ j, ownsField old j = true → InactiveStorage out ⟨j,0⟩) ∨
    (∃ ids, NestedSlot p m key.id key.name key ids ∧ NestedSlot p out key.id key.name key ids ∧
      out.memberActions (.loc key.addr) = [] ∧
      ∀ j ∈ ids, TreeGap out ⟨j,0⟩ ∧ ∃ x y, m.blocks[j]? = some (some x) ∧
        out.blocks[j]? = some (some y) ∧ y.phase = .ended ∧ y.generation = x.generation ∧
        y.destructor = none)
  retry : ∃ next, Lexical.Update p key out .reserve next

private theorem phases {ph : Phase} {loc : String}
    (h : AllowedClassAction ph (.retire loc)) :
    ph = .reserved ∨ ph = .constructing ∨ ph = .destroying := by
  cases h <;> simp

private theorem retirement_of {loc : String} (h : Lexical.Update p key m (.retire loc) out) :
    ∃ old, Retirement p m out key old loc := by
  obtain ⟨old,info⟩ := retained_of h
  have ph := phases (h.image info.original).1
  cases h with
  | flat slot move =>
    obtain ⟨⟨addr,read,write⟩,member,deny,fields⟩ := move.gap slot (.inr ⟨_,rfl⟩)
    obtain ⟨_,_,_,_,_,_,_,retry,_⟩ := move.retry slot info.original
    exact ⟨old,info,ph,⟨addr,read,write,member,deny⟩,
      .inl ⟨move.slot slot,fun j => fields _ j info.original⟩,
      _,.flat (move.slot slot) retry⟩
  | nested slot move =>
    have new := move.slot slot
    have prev := slot
    cases slot with
    | owned owner shape =>
      obtain ⟨here,_,_,single⟩ := owner_info owner
      obtain ⟨root,others⟩ := move.gap owner shape (.inr ⟨_,rfl⟩)
      obtain ⟨_,_,_,_,_,_,ended⟩ := move.retire here shape
      obtain ⟨_,_,retry,_⟩ := move.retry owner shape
      exact ⟨old,info,ph,root,.inr ⟨_,prev,new,move.no_actions here single shape (.inr ⟨_,rfl⟩),
        fun j mem => ⟨others j mem,ended j mem⟩⟩,_,.nested new retry⟩

/-- Nested cancellation schedules the still-completed members before
the retaining guard. The reservation has already been counted, even
when it was an argument, rather than the constructor, that failed. -/
theorem retireClass (step : Step p mode (.live (.retireClass i key :: k) vs m) t)
    (ok : valid b t = true) :
    (∃ out old, t = .live k vs out ∧ Retirement p m out key old i.atLoc ∧
      observe (.live (.retireClass i key :: k) vs m) t = [.retired key.addr old.generation]) ∨
    (∃ ids x, NestedSlot p m key.id key.name key ids ∧ m.blocks[key.addr.block]? = some (some x) ∧
      (x.phase = .reserved ∨ x.phase = .constructing ∨ x.phase = .destroying) ∧
      t = .live (retainedCleanup m i key k) vs m ∧
      observe (.live (.retireClass i key :: k) vs m) t = []) := by
  cases step with
  | retireClass inner =>
    cases inner with
    | flat _ update =>
      obtain ⟨out,rfl,change⟩ := changed update ok
      obtain ⟨old,info⟩ := retirement_of change
      refine .inl ⟨out,old,rfl,info,?_⟩
      change (match out.blocks[key.addr.block]? with
        | some (some x) =>
          if x.phase == Phase.ended then [Event.retired key.addr x.generation] else []
        | _ => []) = _
      rw [info.after]
      rfl
    | nested slot hb allowed clean =>
      have eq := (retainedCleanup_iff slot hb).mp clean
      refine .inr ⟨_,_,slot,hb,phases allowed,by rw [eq],?_⟩
      change (match m.blocks[key.addr.block]? with
        | some (some x) =>
          if x.phase == Phase.ended then [Event.retired key.addr x.generation] else []
        | _ => []) = _
      rw [hb]
      rcases phases allowed with ph|ph|ph <;> simp only [ph] <;> rfl
    | invalid | stale => exact (no_error ok).elim

theorem finishClass (step : Step p mode (.live (.finishClass i key :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ out old, t = .live k vs out ∧ Retirement p m out key old i.atLoc ∧
      observe (.live (.finishClass i key :: k) vs m) t = [.retired key.addr old.generation] := by
  cases step with
  | finishClass inner =>
    obtain ⟨out,rfl,change⟩ := changed inner ok
    obtain ⟨old,info⟩ := retirement_of change
    refine ⟨out,old,rfl,info,?_⟩
    change (match out.blocks[key.addr.block]? with
      | some (some x) =>
        if x.phase == Phase.ended then [Event.retired key.addr x.generation] else []
      | _ => []) = _
    rw [info.after]
    rfl

private theorem explicit_entry {during : Memory}
    (present : during.blocks[key.addr.block]? = some (some old))
    (ok : valid b (explicitBody p i key k vs during) = true) :
    ∃ code out, explicitBody p i key k vs during = .live code vs out ∧
      (out = during ∨ Caller during out) ∧ out.blocks[key.addr.block]? = some (some old) := by
  simp only [explicitBody] at ok ⊢
  split
  · exact ⟨_,_,rfl,.inl rfl,present⟩
  · rename_i nonempty
    rw [ite_eq_right nonempty] at ok
    generalize eq : enterFunction p _ _ _ _ _ = result at ok ⊢
    cases result with
    | error f => exact (no_error ok).elim
    | ok t =>
      obtain ⟨code,out,rfl,frame⟩ := caller eq present
      exact ⟨code,out,rfl,.inr frame,frame.earlier present⟩

/-- An explicit destructor entry uses the actual target binding.
Entering the method cannot invalidate the retained lexical scope. -/
theorem endClass (step : Step p mode (.live (.eval (.endClass i id name) :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ key old during code out, t = .live code vs out ∧
      m.lookup id = .ok (.loc key.addr) ∧ key.name = name ∧
      (ClassTarget p m id name key ∨ NestedTarget p m id name key) ∧
      m.blocks[key.addr.block]? = some (some old) ∧ old.phase = .live ∧
      m.beginDestruction (.loc key.addr) = .ok during ∧ during.scopes = m.scopes ∧
      (out = during ∨ Caller during out) ∧
      out.blocks[key.addr.block]? = some (some {old with phase := .destroying}) ∧
      observe (.live (.eval (.endClass i id name) :: k) vs m) t =
        [.explicit key.addr old.generation] := by
  cases step with
  | endClass inner =>
    obtain ⟨key,sel,ty,go,target⟩ := selection inner ok
    have old : ∃ x, m.blocks[key.addr.block]? = some (some x) := by
      rcases target with h | h
      · cases h with
        | bound _ slot =>
          generalize key.id = x at slot
          cases slot with | localSlot _ atRoot => exact ⟨_,atRoot⟩
      · cases h with
        | bound _ slot =>
          cases slot with
          | owned owner _ => exact ⟨_,(owner_info owner).1⟩
    obtain ⟨x,atRoot⟩ := old
    cases go with
    | error => exact (no_error ok).elim
    | @call during begin =>
      obtain ⟨live,_,scopes,now,_⟩ := beginDestruction_spec atRoot begin
      obtain ⟨code,out,eq,frame,image⟩ := explicit_entry now ok
      refine ⟨key,x,during,code,out,eq,sel,ty,target,atRoot,live,begin,scopes,frame,image,?_⟩
      rw [eq]
      change (match m.lookup id with
        | .ok (.loc a) =>
          match out.blocks[a.block]? with
          | some (some x) => if x.phase == Phase.destroying then [Event.explicit a x.generation] else []
          | _ => []
        | _ => []) = _
      rw [sel]
      simp only [image]
      rfl

private theorem rebuild_entry {ctor : String} {order : List Nat} {g : Nat}
    (pre : Building m key.addr g) (ok : valid b (rebuildBody p i ctor order k vs key m) = true) :
    ∃ code out, rebuildBody p i ctor order k vs key m = .live code (gather order vs).2 out ∧
      Building out key.addr g := by
  simp only [rebuildBody] at ok ⊢
  split at ok <;> try contradiction
  all_goals
    try split at ok <;> try contradiction
  all_goals
    simp_all only [↓reduceIte]
    generalize eq : constructorBody p i _ _ _ _ _ _ _ = result at ok ⊢
    cases result with
    | error f => exact (no_error ok).elim
    | ok t =>
      obtain ⟨code,out,rfl,post⟩ := constructor_frame pre eq
      exact ⟨_,_,rfl,post⟩

/-- Entry consumes the evaluated arguments. The stored generation
remains the one chosen at reservation. Neither argument permutation
nor parameter binding introduces another publication. -/
theorem startClass {ctor : String} {order : List Nat} {j : Info}
    (step : Step p mode (.live (.construct i ctor order :: .commitClass j key :: k) vs m) t)
    (ok : valid b t = true) :
    ∃ mid old code out, t = .live code (gather order vs).2 out ∧
      RetainedSlot p m mid key old (.start false) ∧ old.phase = .reserved ∧
      Building out key.addr old.generation ∧
      observe (.live (.construct i ctor order :: .commitClass j key :: k) vs m) t =
        [.started key.addr old.generation] := by
  cases step with
  | beginCtor launch =>
    cases launch with
    | fresh => contradiction
    | replace site update =>
      cases site
      obtain ⟨mid,rfl,change⟩ := changed update ok
      obtain ⟨old,info⟩ := retained_of change
      have prior : old.phase = .reserved := by
        have ph := classAllowed_iff.mp (change.image info.original).1
        cases eq : old.phase <;> first | rfl | simp [classAllowed,eq] at ph
      have pre : Building mid key.addr old.generation := ⟨_,info.after,rfl,rfl⟩
      obtain ⟨code,out,eq,now⟩ := rebuild_entry pre ok
      refine ⟨mid,old,code,out,eq,info,prior,now,?_⟩
      rw [eq]
      obtain ⟨x,hx,ph,gen⟩ := now
      change (match out.blocks[key.addr.block]? with
        | some (some x) =>
          if x.phase == Phase.constructing then [Event.started key.addr x.generation] else []
        | _ => []) = _
      rw [hx]
      simp only [ph,gen]
      rfl

end Theseus.Ledger
