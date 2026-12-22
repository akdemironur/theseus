import WideModel

noncomputable section
namespace OwnerReset.Wide
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def record (s : Site) (q : Unique.Point) : Batch :=
  [(ownerKey s.root,.owner .auto (.record cls) 1),
   (ownerKey s.member,.owner .member (.ptr .int) 1),
   (cellKey s.field,.cell 0 (.ptr .int) .live (Unique.ptr q)),
   (ownerKey (s.root+1),.owner .member .int 1),
   (cellKey s.mark,.cell 0 .int .live (.num s.tag))]

def resources (s : Site) (h : Unique.Holding) : Batch :=
  record s (Unique.targetOf h) ++ Unique.payload h

variable {s : Site} {m out : Memory} {q r : Unique.Point}
  {γ : GName} {x y : Unique.Holding} {cost : Nat} {events : Word}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack}

theorem Supports.covers (sup : Supports m s q) : Covers m (record s q) s.ownsBlock := by
  intro key e valid inside
  simp only [record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
  rcases inside with root|member|tag
  · exact .inl (valid.record (name := cls) root sup.header rfl)
  · obtain ⟨_,present⟩ := sup.member
    rcases valid.single member present rfl with own|cell
    · exact .inr (.inl own)
    · exact .inr (.inr (.inl cell))
  · exact .inr (.inr (.inr (valid.single tag sup.tag.present rfl)))

theorem Supports.read (sup : Supports m s (Unique.targetOf x)) :
    heap γ m ∗ tickets γ (resources s x) ⊢ ⌜Ready m s (Unique.targetOf x)⌝ := by
  simp only [resources,record,List.cons_append,List.nil_append,tickets]
  iintro ⟨H,-,-,X,-⟩
  have ok : heap γ m ∗ ticket γ (cellKey s.field)
      (.cell 0 (.ptr .int) .live (Unique.ptr (Unique.targetOf x))) ⊢
      ⌜∃ b, Slot m s.field b 0 (.ptr .int) .live (Unique.ptr (Unique.targetOf x))⌝ :=
    Indexed.agreement
  ihave %slot := ok $$ [$H $X]
  ipureintro
  obtain ⟨b,hb⟩ := slot
  obtain ⟨v,hv⟩ := sup.member
  cases Option.some.inj (Option.some.inj (hb.present.symm.trans hv))
  have stored : v = Unique.ptr (Unique.targetOf x) := hb.stored
  subst v
  exact ⟨sup.nz,sup.header,sup.tag,hb,sup.target⟩

theorem valid {key : Key} {entry : Entry} (h : Ready out s r)
    (mem : (key,entry) ∈ record s r) : Valid out key entry := by
  simp only [record,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := s.header .live) ⟨h.nz,h.header,rfl,rfl,rfl⟩
  · exact .allocation (b := s.image r) ⟨h.field.nz,h.field.present,rfl,rfl,rfl⟩
  · exact .element h.field
  · exact .allocation (b := s.flag) ⟨h.tag.nz,h.tag.present,rfl,rfl,rfl⟩
  · exact .element h.tag

theorem exchange (sup : Supports m s (Unique.targetOf x))
    (after : Ready out s r) (post : Unique.Post m out cost (· = s.member) (Unique.targetOf x)) :
    heap γ m ∗ tickets γ (resources s x) ⊢ |==>
      (heap γ out ∗ tickets γ (record s r)) := by
  have cover := sup.covers.append (Unique.payload.covers (h := x) sup.target)
  refine heap.exchange cover ?_ (fun _ _ => valid after) ?_ ?_ after.field.runtime
  · simp [record,ownerKey,cellKey,Site.field,Site.member,Site.mark]
  · intro key mem
    simp only [record,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inr rfl)))
    · exact .inl (.inl (.inr (.inr rfl)))
  · intro j lt outside
    exact post.other j lt (fun w => outside (.inl (.inr (.inl w)))) (fun eq => outside (.inr eq))

theorem separate :
    tickets γ (resources s x) ∗ Unique.asset γ y ⊢ ⌜Unique.Apart x y⌝ := by
  unfold resources
  iintro ⟨R,Y⟩
  ihave ⟨-,A⟩ := (tickets.append _ _).1 $$ R
  ihave X := Unique.payload.asset.1 $$ A
  iapply Unique.asset.apart $$ [$X $Y]

structure Args where
  m : Memory
  s : Site
  x : Unique.Holding

def inputs (a : Args) : Prop := Supports a.m a.s (Unique.targetOf a.x)

def Transfer (a : Args) (p : Program) (y : Unique.Holding) (cost : Nat) (events : Word) : Prop :=
  ∀ (γ : GName) (i : Info) (order : List Nat) (stack vs : Stack) (k : Code),
    gather order stack = ([.ptr a.s.loc,Unique.ptr (Unique.targetOf y)],vs) →
    Object.Ordinary k → a.m.blocks.size + cost ≤ 2^31 →
    Indexed.Rule γ p (.live (.invoke i reset.key order :: k) stack a.m)
      a.m iprop(tickets γ (resources a.s a.x) ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = events ∧
        Ready out a.s (Unique.targetOf y) ∧
        out.blocks[a.s.root+1]? = a.m.blocks[a.s.root+1]? ∧
        Unique.Post a.m out cost (· = a.s.member) (Unique.targetOf a.x)⌝ ∗
        tickets γ (resources a.s y)))

def Parent (a : Args) (p : Program) (pay : Nat) : Prop :=
  Transfer a p none 8 (Replay.word a.m) ∧
  ∀ j n, Unique.Target a.m (some j) → a.m.blocks[0]? = some none →
    Transfer a p (some (j,n)) pay []

theorem liftReplacement (sup : Supports m s (Unique.targetOf x))
    (target : Unique.Target m (Unique.targetOf y))
    (path : Ready m s (Unique.targetOf x) →
      Segment p (.live (.invoke i reset.key order :: k) stack m)
        (.live k (.unit :: vs) (output m s (Unique.targetOf x) (Unique.targetOf y) cost)) events) :
    Indexed.Rule γ p (.live (.invoke i reset.key order :: k) stack m)
      m iprop(tickets γ (resources s x) ∗ Unique.asset γ y) k vs
      (fun e out ev => iprop(⌜e = .value .unit ∧ ev = events ∧
        Ready out s (Unique.targetOf y) ∧ out.blocks[s.root+1]? = m.blocks[s.root+1]? ∧
        Unique.Post m out cost (· = s.member) (Unique.targetOf x)⌝ ∗ tickets γ (resources s y))) := by
  have read : heap γ m ∗ (tickets γ (resources s x) ∗ Unique.asset γ y) ⊢
      ⌜Ready m s (Unique.targetOf x) ∧ Unique.Apart x y⌝ := by
    iintro ⟨W,R,Y⟩
    ihave %h := sup.read $$ [$W $R]
    ihave %ne := separate $$ [$R $Y]
    ipureintro
    exact ⟨h,ne⟩
  apply Rule.inspect read
  rintro ⟨h,ne⟩
  have post := effect h (Unique.targetOf y) cost
  have after := ready h target ne cost
  refine Rule.lift (out := output m s (Unique.targetOf x) (Unique.targetOf y) cost)
    (exit := .value .unit) (path h) ?_
  iintro ⟨W,R,Y⟩
  imod exchange sup after post $$ [$W $R] with ⟨W,T⟩
  ihave Z := Unique.payload.asset.2 $$ Y
  imodintro
  iframe W
  isplitl []
  · ipureintro
    exact ⟨rfl,rfl,after,tagPreserved h post,post⟩
  · unfold resources
    iapply (tickets.append _ _).2 $$ [$T $Z]

#print axioms exchange
#print axioms liftReplacement
end OwnerReset.Wide
end
