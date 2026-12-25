import Theseus.Framework.Automatic.Cut
import Theseus.Framework.Automatic.Union
import Theseus.Framework.Automatic.Finish

/-! A local rule needs the receiver, its resources and the actual lookup.
The surrounding inventory may include objects from other interfaces. -/
noncomputable section
namespace Theseus.Framework.Automatic.Table
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {T : Table α} {S : Table β} {f : α → β}
  {p : Program} {m out : Memory} {γ : GName} {n cost j : Nat} {a b : α}
  {xs ys zs : List β} {old new : List α} {e : Expr} {v : Value} {key : String} {s : Stmt}

theorem Inclusion.owns (h : Inclusion T S f) :
    S.book.owns (old.map f) j ↔ T.book.owns old j := by
  constructor
  · rintro ⟨u,mem,support⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact ⟨x,hx,by simpa only [book,h.owned] using support⟩
  · rintro ⟨x,hx,support⟩
    exact ⟨f x,List.mem_map_of_mem hx,by simpa only [book,h.owned] using support⟩

theorem Inclusion.patch (h : Inclusion T S f) (change : Patch T.book old new m out cost) :
    Patch S.book (old.map f) (new.map f) m out cost := by
  refine ⟨?_, change.size, fun j lt outside => change.idle j lt (mt h.owns.mpr outside), ?_, ?_⟩
  · intro u mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    exact Eq.mpr (h.valid out x) (change.live x hx)
  · exact fun j hj => (change.paid j (h.owns.mp hj)).imp_left h.owns.mpr
  · exact fun j block ge live => h.owns.mpr (change.added j block ge live)

theorem Inclusion.inward (h : Inclusion T S f) (change : Patch S.book (old.map f) (new.map f) m out cost) :
    Patch T.book old new m out cost := by
  refine ⟨?_,change.size,fun j lt away => change.idle j lt (mt h.owns.mp away),?_,?_⟩
  · exact fun x hx => Eq.mp (h.valid out x) (change.live (f x) (List.mem_map_of_mem hx))
  · exact fun _ owned => (change.paid _ (h.owns.mpr owned)).imp_left h.owns.mp
  · exact fun _ _ ge live => h.owns.mp (change.added _ _ ge live)

theorem Inclusion.bundle (h : Inclusion T S f) (γ : GName) (xs : List α) :
    S.bundle γ (xs.map f) = T.bundle γ xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,Table.bundle,ih,h.resource]

/-- Changing the inventory representation preserves a local rule in
    either direction. The machine state, continuation, cost, exit and
    physical scopes stay fixed, even when no bindings are consumed. -/
theorem Inclusion.transfer (h : Inclusion T S f) (old new : List α)
    {scopes : List Scope} {exit : Exit} {start : State} {k : Code} {vs : Stack} :
    Rule γ p start m (S.bundle γ (old.map f)) k vs
      (S.localEffect (old.map f) (new.map f) m scopes cost γ exit) ↔
    Rule γ p start m (T.bundle γ old) k vs (T.localEffect old new m scopes cost γ exit) := by
  have eq (out : Memory) : Patch S.book (old.map f) (new.map f) m out cost =
      Patch T.book old new m out cost := propext ⟨h.inward,h.patch⟩
  unfold localEffect
  simp only [h.bundle,eq]

/-- One method, independent of the types and ordering of every other binding. -/
def Operation (T : Table α) (p : Program) (key : String) (a : α) (n : Nat)
    (e : Expr) (v : Value) (b : α) (cost : Nat) :=
  ∀ {m : Memory} γ k vs, T.valid m a → m.lookup key = .ok (.loc (T.loc a)) →
    m.blocks.size = n → m.blocks[0]? = some none → m.constantFloor = none → Object.Ordinary k →
    Rule γ p (.live (.eval e :: k) vs m) m (T.bundle γ [a]) k vs
      (T.localEffect [a] [b] m m.scopes cost γ (.value v))

theorem Operation.liftWith {ready : List β → Prop} (op : T.Operation p key a n e v b cost) (h : Inclusion T S f)
    (cut : Edit S.id key (f a) (f b) xs zs zs ys)
    (same : S.scope xs = S.scope ys) (apart : S.separate ys) (order : ready ys) :
    Expression (S.bookWith ready) p xs n e v ys cost := by
  intro m rest γ k vs ok ordinary
  refine transactWith (T := S) (ready := ready) (old := [f a]) (new := [f b]) (zs := zs)
    ok cut.before cut.after apart order ?_
  intro _
  have located := accessed (forget ok) cut
  have loc : S.loc (f a) = T.loc a := by simp only [Table.loc,h.root]
  rw [loc] at located
  have live := extract cut.before (forget ok)
  rw [h.valid] at live
  have rule := (h.transfer [a] [b]).mpr (op γ k vs live located ok.size ok.zero ok.runtime ordinary)
  have names : m.scopes = S.scope ys :: rest := ok.scopes.trans (congrArg (· :: rest) same)
  rw [names] at rule
  exact rule

theorem Operation.lift (op : T.Operation p key a n e v b cost) (h : Inclusion T S f)
    (cut : Edit S.id key (f a) (f b) xs zs zs ys)
    (same : S.scope xs = S.scope ys) (apart : S.separate ys) (order : S.ordered ys) :
    Expression S.book p xs n e v ys cost :=
  Operation.liftWith (ready := S.ordered) op h cut same apart order

def extend (T : Table α) (a : α) (current : Scope) : Scope :=
  { current with names := (T.id a,T.loc a) :: current.names
                 owned := T.root a :: current.owned
                 exits := match T.pending a with
                   | none => current.exits
                   | some item => item :: current.exits }

theorem extend_scope (S : Table β) (a : β) (xs : List β) :
    S.extend a (S.scope xs) = S.scope (a::xs) := by
  simp only [extend,scope,List.map_cons,List.filterMap_cons]
  cases S.pending a <;> rfl

theorem Inclusion.extend (h : Inclusion T S f) (a : α) (sc : Scope) :
    T.extend a sc = S.extend (f a) sc := by
  simp only [Table.extend,pending,loc,h.root,h.id,h.dtor]

/-- An initializer may depend on the caller scope and the freshness of
the next slot. It may not change any of the caller's existing storage. -/
def Introduction (T : Table α) (p : Program) (n : Nat) (s : Stmt) (a : α) (cost : Nat) :=
  ∀ {m : Memory} {sc rest} γ k, m.scopes = sc :: rest →
    m.blocks.size = n → m.blocks[0]? = some none → m.constantFloor = none →
    sc.exits.filter (·.2 != .loc ⟨n,0⟩) = sc.exits → Object.Ordinary k →
    Rule γ p (.live (.exec s :: k) [] m) m (T.bundle γ []) k []
      (T.localEffect [] [a] m (T.extend a sc :: rest) cost γ .fall)

theorem Introduction.liftWith {ready : List β → Prop} (op : T.Introduction p n s a cost) (h : Inclusion T S f)
    (apart : S.separate (f a::xs)) (order : ready (f a::xs)) :
    Command (S.bookWith ready) p xs n s (f a::xs) cost := by
  intro m rest γ k ok ordinary
  have keep : (S.scope xs).exits.filter (·.2 != .loc ⟨n,0⟩) = (S.scope xs).exits := by
    apply List.filter_eq_self.mpr
    intro pair mem
    obtain ⟨u,hu,hp⟩ := List.mem_filterMap.mp mem
    unfold pending at hp
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    have prior : S.root u < n := ok.size ▸ S.book.bound (ok.live u hu) (S.contains u)
    change (!(S.root u == n && (0 : Nat) == 0)) = true
    simp [Nat.ne_of_lt prior]
  refine transactWith (T := S) (ready := ready) (old := []) (new := [f a]) (zs := xs) ok (.refl _) (.refl _) apart order ?_
  intro _
  have rule := (h.transfer [] [a]).mpr
    (op (sc := S.scope xs) γ k ok.scopes ok.size ok.zero ok.runtime keep ordinary)
  rw [h.extend,extend_scope] at rule
  exact rule

theorem Introduction.lift (op : T.Introduction p n s a cost) (h : Inclusion T S f)
    (apart : S.separate (f a::xs)) (order : S.ordered (f a::xs)) :
    Command S.book p xs n s (f a::xs) cost :=
  Introduction.liftWith (ready := S.ordered) op h apart order

end Table

/-! A returning branch enters an empty lexical scope. A method in its
return expression may change the receiver and spend fresh slots. Recover
the updated inventory after the return jump leaves the empty scope. -/

open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {α β : Type} {T : Table α} {S : Table β} {f : α → β} {L : Ledger β}
  {p : Program} {n cost d : Nat} {a b : α} {xs ys zs : List β}
  {e : Expr} {v : Value} {key : String} {ss : List Stmt} {x z : Int}

def Returning (L : Ledger β) (p : Program) (xs : List β) (n : Nat) (e : Expr)
    (v : Value) (ys : List β) (cost : Nat) :=
  ∀ {m rest} (γ : GName) (k : Code) (vs : Stack), Frame L xs rest n m → Object.Ordinary k →
    Rule γ p (.live (.eval e :: .jump .ret :: .leave :: k) vs m.enter)
      m (L.resources γ xs) k vs (result L ys rest (n+cost) γ (.ret v))

namespace Table

theorem Operation.returning {ready : List β → Prop} (op : T.Operation p key a n e v b cost)
    (h : Inclusion T S f) (cut : Edit S.id key (f a) (f b) xs zs zs ys)
    (same : S.scope xs = S.scope ys) (apart : S.separate ys) (order : ready ys) :
    Returning (S.bookWith ready) p xs n e v ys cost := by
  intro m rest γ k vs ok ordinary
  refine transactWith (T := S) (ready := ready) (old := [f a]) (new := [f b]) (zs := zs)
    ok cut.before cut.after apart order ?_
  intro _
  have located := accessed (forget ok) cut
  have loc : S.loc (f a) = T.loc a := by simp only [Table.loc,h.root]
  rw [loc] at located
  have live := extract cut.before (forget ok)
  rw [h.valid] at live
  have inner : T.valid m.enter a := T.keep live (fun _ _ => rfl) ok.zero ok.runtime
  have outside : ¬ T.book.owns [a] 0 := by
    rintro ⟨u,mem,owned⟩
    obtain rfl := List.mem_singleton.mp mem
    obtain ⟨_,alive⟩ := T.present live owned
    cases alive.symm.trans ok.zero
  have shift : heap γ m ⊢ heap γ m.enter := heap.transport (fun _ _ h => h) ok.runtime
  have enter : S.bundle γ [f a] = T.bundle γ [a] := h.bundle γ [a]
  have exit : S.bundle γ [f b] = T.bundle γ [b] := h.bundle γ [b]
  intro hist post R next
  rw [enter]
  iintro ⟨W,A,Z⟩
  ihave H := shift $$ W
  iapply (op γ (.jump .ret :: .leave :: k) vs inner located ok.size ok.zero ok.runtime
    ordinary hist post R ?_) $$ [$H $A $Z]
  intro actual out events
  unfold effect localEffect at next
  iintro ⟨W,⟨%facts,B⟩,Z⟩
  obtain ⟨rfl,rfl,sc,rt,patch⟩ := facts
  obtain ⟨blocks,scopes⟩ := out
  change scopes = {} :: m.scopes at sc
  subst scopes
  let mid : Memory := ⟨blocks,m.scopes⟩
  have zero : mid.blocks[0]? = some none :=
    (patch.idle 0 (Nat.pos_of_ne_zero ok.nz) outside).trans ok.zero
  have restored : Patch T.book [a] [b] m mid cost :=
    ⟨fun u mem => T.keep (patch.live u mem) (fun _ _ => rfl) zero ok.runtime,
     patch.size,patch.idle,patch.paid,patch.added⟩
  have back : heap γ ⟨blocks,{} :: m.scopes⟩ ⊢ heap γ mid := heap.transport (fun _ _ h => h) ok.runtime
  have jump : To p (resume (.jump .ret :: .leave :: k) vs (.value v) ⟨blocks,{} :: m.scopes⟩)
      (resume k vs (.ret v) mid) := Arguments.jumpScope rfl
  ihave V := back $$ W
  iapply jump.wp (next (.ret v) mid []) $$ [$V $Z B]
  rw [exit]
  iframe B
  ipureintro
  have names : m.scopes = S.scope xs :: rest := ok.scopes
  exact ⟨rfl,rfl,names.trans (congrArg (· :: rest) same),ok.runtime,h.patch restored⟩

end Table

/-- The nested return consumes any expression producing a return value,
    including calls which change ownership or allocate private slots. -/
theorem Run.innerExpression (read : Returning L p xs n e (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some e)] :: ss) x := by
  subst z
  intro γ Q m finish before
  let k := ss.map Instr.exec ++ End.normal.suffix
  have go : To p (.live (.exec (.block [.ret (some e)]) :: k) [] m)
      (.live (.eval e :: .jump .ret :: .leave :: k) [] m.enter) :=
    Arguments.block.trans (Segment.one rfl rfl)
  apply go.wp
  refine result.use (read γ k [] before (End.normal.ordinary ss)) ?_
  exact fun mid current => (earlyJump ss).wp (cleanup.returned current space finish)

theorem Run.innerCall {i : Info} {name : String} {args : List Expr}
    (read : Returning L p xs n (.call i name args) (.num z) ys cost)
    (answer : z = x) (cleanup : Cleanup L p ys d) (space : n + cost + d ≤ 2^31) :
    Run L p .normal xs n (.block [.ret (some (.call i name args))] :: ss) x :=
  Run.innerExpression read answer cleanup space

end Theseus.Framework.Automatic
