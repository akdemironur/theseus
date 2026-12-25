import Theseus.Framework.Automatic.Cut
import Theseus.Framework.Automatic.Union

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
  · intro x hx
    exact Eq.mp (h.valid out x) (change.live (f x) (List.mem_map_of_mem hx))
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

end Theseus.Framework.Automatic.Table
