# Core lifetime theorem signatures

These are the types printed by Lean for the principal results in
[CoreLifetime](CoreLifetime.md), [Ledger](Ledger.md) and
[FixtureProofs](FixtureProofs.md). Names are relative to `Theseus`.
After `lake build theseus Theseus`, print every new public theorem type from the audit with

```sh
{ sed '/^open Theseus$/q' tests/Audit.lean
  sed -n '/^-- Generation-aware lifetime proofs/,$s/^#print axioms /#check /p' tests/Audit.lean
} | lake env lean --stdin
```

## Local verification and prefix safety

```lean
Theseus.CoreLife.screen_sound {p : Program} (h : CoreLife.screen p = true) : CoreLife.Fragment p

Theseus.CoreLife.Accepted.fragment {p : Program} (a : CoreLife.Accepted p) : CoreLife.Fragment p

Theseus.CoreLife.Accepted.declarative {p : Program} (h : CoreLife.Accepted p) : CoreLife.Declarative p

Theseus.CoreLife.Validator.infer_sound {p : Program} {x : CoreLife.Point} {Q : CoreLife.Point → Prop}
  {ys : List CoreLife.Point} (h : CoreLife.Validator.infer p x = some ys)
  (rest : ∀ (y : CoreLife.Point), y ∈ ys → CoreLife.Region CoreLife.checks p y Q) :
  CoreLife.Region CoreLife.checks p x Q

Theseus.CoreLife.Closed.stable {c : CoreLife.Checks} {p : Program} {x : CoreLife.Point} (h : CoreLife.Closed c p x) :
  ∃ I, I x ∧ CoreLife.Stable c p I

Theseus.CoreLife.initialization {p : Program} {I : CoreLife.Point → Prop} (rules : CoreLife.Stable CoreLife.checks p I)
  (entry : I (CoreLife.start p)) : CoreLife.Invariant [] (initial p) Ledger.empty

Theseus.CoreLife.preservation {p : Program} {s t : State} {w : List Ledger.Event} {b : Ledger.Book}
  {I : CoreLife.Point → Prop} (rules : CoreLife.Stable CoreLife.checks p I) (label : I { state := s, book := b })
  (past : Ledger.replay Ledger.empty w = some b) (st : Step p Policy.all s t) :
  ∃ d, I { state := t, book := d } ∧ CoreLife.Transition s t b d ∧ CoreLife.Invariant (w ++ Ledger.observe s t) t d

Theseus.CoreLife.prefix_safety {p : Program} {s : State} {w : List Ledger.Event} {I : CoreLife.Point → Prop}
  (rules : CoreLife.Stable CoreLife.checks p I) (entry : I (CoreLife.start p))
  (path : Ledger.Walk p Policy.all (initial p) w s) : CoreLife.SafeCut p w s

Theseus.CoreLife.lifetime_safety {p : Program} (accepted : CoreLife.Accepted p) :
  CoreLife.Declarative p ∧
    (∀ {w : List Ledger.Event} {s : State}, Ledger.Walk p Policy.all (initial p) w s → CoreLife.SafeCut p w s) ∧
      (∀ (f : Fault), ¬Reaches p Policy.all (initial p) (State.final (Outcome.fault f))) ∧
        Acc (fun t s => Step p Policy.all s t) (initial p) ∧
          ∃ w o, Ledger.Walk p Policy.all (initial p) w (State.final o) ∧ CoreLife.Permitted o

Theseus.CoreLife.lifetime_guarantees {p : Program} (a : CoreLife.Accepted p) :
  CoreLife.Declarative p ∧
    (∀ {w : List Ledger.Event} {s : State},
        Ledger.Walk p Policy.all (initial p) w s → ∃ b, CoreLife.Guarantees p w s b) ∧
      (∀ (f : Fault), ¬Reaches p Policy.all (initial p) (State.final (Outcome.fault f))) ∧
        Acc (fun t s => Step p Policy.all s t) (initial p) ∧
          ∃ t v o, Step p Policy.all (initial p) t ∧ Ledger.Walk p Policy.all t v (State.final o) ∧ CoreLife.Permitted o

Theseus.CoreLife.Accepted.guarantees {p : Program} {s : State} {w : List Ledger.Event} (a : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w s) : ∃ b, CoreLife.Guarantees p w s b

Theseus.CoreLife.Invariant.unique_book {s : State} {w : List Ledger.Event} {b c : Ledger.Book}
  (i : CoreLife.Invariant w s b) (j : CoreLife.Invariant w s c) : b = c

Theseus.CoreLife.Accepted.nonempty {p : Program} (a : CoreLife.Accepted p) :
  ∃ t v o, Step p Policy.all (initial p) t ∧ Ledger.Walk p Policy.all t v (State.final o) ∧ CoreLife.Permitted o

Theseus.CoreLife.Accepted.reachable {p : Program} {s : State} (a : CoreLife.Accepted p)
  (path : Reaches p Policy.all (initial p) s) : ∃ w, Ledger.Walk p Policy.all (initial p) w s ∧ CoreLife.SafeCut p w s

Theseus.CoreLife.Accepted.outcomes {p : Program} {w : List Ledger.Event} {o : Outcome} (a : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.final o)) :
  (∃ z,
      o = Outcome.normal z ∧
        (List.filterMap Ledger.Event.issue w).Perm (List.filterMap Ledger.Event.entry w) ∧
          (List.filterMap Ledger.Event.issue w).Nodup ∧ (List.filterMap Ledger.Event.entry w).Nodup) ∨
    o = Outcome.terminated "exception escaped cleanup during unwinding"

Theseus.CoreLife.Accepted.terminates {p : Program} (a : CoreLife.Accepted p) :
  Acc (fun t s => Step p Policy.all s t) (initial p)

Theseus.CoreLife.Accepted.extend {p : Program} {s : State} {w : List Ledger.Event} (a : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w s) :
  ∃ v o, Ledger.Walk p Policy.all s v (State.final o) ∧ CoreLife.Permitted o
```

## Ownership and cleanup

```lean
Theseus.Owned.Forest.root {m : Memory} {i : Nat} {b : Block} (h : Owned.Forest m) (hb : m.blocks[i]? = some (some b))
  (tr : Owned.Tracked b) : ∃ r, Owned.Owns m r i

Theseus.Owned.Forest.separated {m : Memory} {i j k : Nat} (h : Owned.Forest m) (left : Owned.Owns m i j)
  (right : Owned.Owns m k j) : i = k

Theseus.Owned.Forest.borrowed {m : Memory} {i : Nat} {a : Addr} (h : Owned.Forest m) (ref : Owned.External m a)
  (tree : Owned.Owns m i a.block) : False

Theseus.Owned.Roster.complete {m : Memory} {r : Ledger.Root} {j : Nat} (ro : Owned.Roster m r) (fm : Owned.Forest m)
  (present : Ledger.Root.Present m r) (live : r.phase = Phase.live) (path : Lifetime.Contained m r.ticket.addr.block j)
  (proper : j ≠ r.ticket.addr.block) :
  ∃ c,
    m.blocks[j]? = some (some c) ∧
      c.storage = Storage.member ∧
        c.phase = Phase.live ∧
          c.generation = r.ticket.generation ∧
            (Lifetime.IsRecord c ↔
              ∃ t, t ∈ r.members ∧ t.addr = { block := j } ∧ t.generation = c.generation ∧ c.destructor = some t.dtor)

Theseus.CoreLife.Accepted.frame {p : Program} {w : List Ledger.Event} {m n : Memory} {k l : Code} {vs us : Stack}
  (a : CoreLife.Accepted p) (path : Ledger.Walk p Policy.all (initial p) w (State.live k vs m))
  (st : Step p Policy.all (State.live k vs m) (State.live l us n)) :
  ∃ r, ∀ (i : Nat), Owned.Root m i → i ≠ r → Owned.Preserved m n i

Theseus.CoreLife.Accepted.fold_frames {m n : Memory} {k l : Code} {vs us : Stack} {p : Program}
  {w v : List Ledger.Event} (h : CoreLife.Accepted p)
  (prior : Ledger.Walk p Policy.all (initial p) w (State.live k vs m))
  (part : Ledger.Walk p Policy.all (State.live k vs m) v (State.live l us n)) :
  ∃ changed,
    CoreLife.Edits p (State.live k vs m) v changed (State.live l us n) ∧
      ∀ (xs : List Nat),
        Owned.Inventory m xs →
          Owned.Inventory n (Owned.survivors xs changed) ∧ Owned.Keeps m n (Owned.survivors xs changed)

Theseus.CoreLife.Accepted.lexical_order {m : Memory} {k : Code} {vs : Stack} {p : Program} {w : List Ledger.Event}
  (h : CoreLife.Accepted p) (run : Ledger.Walk p Policy.all (initial p) w (State.live k vs m)) :
  ∃ b,
    CoreLife.Invariant w (State.live k vs m) b ∧
      ∀ (slots : List (Addr × String)),
        slots.Sublist (List.map Ledger.Root.slot b.roots) →
          slots.Sublist (List.filterMap Ledger.Event.declaration w).reverse ∧ slots.Sublist (Ledger.exits m)

Theseus.CoreLife.Accepted.cleanup_order {p : Program} {w v : List Ledger.Event} {s t : State} (a : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w s) (part : Ledger.Walk p Policy.all s v t) :
  ∃ b c, CoreLife.Invariant w s b ∧ CoreLife.Invariant (w ++ v) t c ∧ Ledger.Ordered b v c

Theseus.CoreLife.Accepted.normal_cleanup {p : Program} {w v : List Ledger.Event} {s : State} {n : Int}
  (a : CoreLife.Accepted p) (path : Ledger.Walk p Policy.all (initial p) w s)
  (part : Ledger.Walk p Policy.all s v (State.final (Outcome.normal n))) :
  ∃ b,
    CoreLife.Invariant w s b ∧
      (List.map Ledger.Root.slot b.roots).Sublist
          (List.map Ledger.ticketSlot (List.filterMap Ledger.Event.dispatch v)) ∧
        (List.map Ledger.identityOf b.members).Sublist (List.filterMap Ledger.Event.entry v) ∧
          ∀ (r : Ledger.Root),
            r ∈ b.roots → (List.map Ledger.identityOf r.due).Sublist (List.filterMap Ledger.Event.entry v)

Theseus.Ledger.replay_ordered {b c : Ledger.Book} {v : List Ledger.Event} (rest : Ledger.replay b v = some c) :
  Ledger.Ordered b v c

Theseus.Ledger.Walk.erase {p : Program} {mode : Policy} {s t : State} {v : List Ledger.Event}
  (h : Ledger.Walk p mode s v t) : RollbackTrace.Walk p mode s (List.filterMap Ledger.Event.project v) t

Theseus.Ledger.replay_conservation {b : Ledger.Book} {w : List Ledger.Event}
  (h : Ledger.replay Ledger.empty w = some b) :
  (List.filterMap Ledger.Event.issue w).Perm (List.map Ledger.identityOf b.queue ++ List.filterMap Ledger.Event.entry w)

Theseus.CoreLife.Invariant.previously_issued {a : Addr} {w : List Ledger.Event} {s : State} {g : Nat} {b : Ledger.Book}
  {e : Ledger.Event} {before after : List Ledger.Event} (inv : CoreLife.Invariant w s b)
  (cut : w = before ++ e :: after) (entry : e.entry = some (a, g)) : (a, g) ∈ List.filterMap Ledger.Event.issue before

Theseus.CoreLife.Accepted.registration {p : Program} {m : Memory} {k : Code} {vs : Stack} {w : List Ledger.Event}
  {t : State} {d : String} {obj : Value} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.register d obj :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.register d obj :: k) vs m) t) :
  ∃ a x out b c,
    obj = Value.loc a ∧
      a.index = 0 ∧
        d.isEmpty = false ∧
          m.blocks[a.block]? = some (some x) ∧
            x.phase = Phase.constructing ∧
              t = State.live k (Value.loc a :: vs) out ∧
                out.blocks[a.block]? =
                    some
                      (some
                        { storage := x.storage, localDecl := x.localDecl, owedAt := x.owedAt,
                          generation := x.generation, ty := x.ty, size := x.size, fill := x.fill, cells := x.cells,
                          variants := x.variants, fields := x.fields, position := x.position,
                          destructor := x.destructor, recordBytes := x.recordBytes, elements := x.elements,
                          pending := x.pending, arraySite := x.arraySite, rowSite := x.rowSite, whole := x.whole,
                          derivedRoot := x.derivedRoot, zeroed := x.zeroed }) ∧
                  out.actions.head? = some (d, Value.loc a) ∧
                    have q := { addr := a, generation := x.generation, dtor := d };
                    have e := Ledger.Event.registered q (x.storage == Storage.member);
                    Ledger.observe (State.live (Instr.register d obj :: k) vs m) t = [e] ∧
                      Ledger.replay Ledger.empty w = some b ∧
                        b.pending = none ∧
                          CoreLife.Invariant (w ++ [e]) t c ∧
                            (x.storage = Storage.auto ∧
                                Owned.Root out a.block ∧
                                  x.generation = 0 ∧
                                    (∀ (r : Ledger.Root), r ∈ b.roots → r.ticket.addr ≠ a) ∧
                                      c.roots = { ticket := q, phase := Phase.live, members := b.members } :: b.roots ∧
                                        c.members = [] ∨
                              x.storage = Storage.member ∧
                                c.roots = b.roots ∧ c.members = b.members ∧ c.pending = some q ∧ Ledger.Temporary out q)

Theseus.CoreLife.Accepted.transfer {p : Program} {m : Memory} {k : Code} {vs : Stack} {w : List Ledger.Event} {i : Info}
  {t : State} {f : Param} {dest : Option Value} {name : String} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.initField i dest f :: k) vs m))
  (ty : f.ty = Ty.record name) (ref : f.isRef = false)
  (st : Step p Policy.all (State.live (Instr.initField i dest f :: k) vs m) t) :
  ∃ parent a rest out x slot d b c,
    fieldOwner m dest = Except.ok (Value.loc parent) ∧
      parent.block < a.block ∧
        vs = Value.loc a :: rest ∧
          t = State.live k rest out ∧
            m.blocks[a.block]? = some (some x) ∧
              x.phase = Phase.live ∧
                x.destructor = none ∧
                  out.blocks[a.block]? =
                      some
                        (some
                          { storage := x.storage, phase := x.phase, localDecl := x.localDecl, owedAt := x.owedAt,
                            generation := x.generation, ty := x.ty, size := x.size, fill := x.fill, cells := x.cells,
                            scalarPrefix := x.scalarPrefix, variants := x.variants, fields := x.fields,
                            position := x.position, destructor := some d, recordBytes := x.recordBytes,
                            elements := x.elements, pending := x.pending, arraySite := x.arraySite,
                            rowSite := x.rowSite, whole := x.whole, derivedRoot := x.derivedRoot,
                            zeroed := x.zeroed }) ∧
                    PendingMember out slot d a ∧
                      have ticket := { addr := a, generation := x.generation, dtor := d };
                      Ledger.observe (State.live (Instr.initField i dest f :: k) vs m) t =
                          [Ledger.Event.adopted ticket] ∧
                        Ledger.replay Ledger.empty w = some b ∧
                          b.pending = some ticket ∧
                            Ledger.replay Ledger.empty (w ++ [Ledger.Event.adopted ticket]) = some c ∧
                              c.pending = none ∧ c.members = ticket :: b.members ∧ ticket.Eligible out

Theseus.CoreLife.Accepted.failed_constructor {p : Program} {m : Memory} {k : Code} {vs : Stack} {w : List Ledger.Event}
  {d : String} {obj : Value} {ex : ExceptionObject} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.propagate ex :: Instr.register d obj :: k) vs m)) :
  ∃ a x,
    obj = Value.loc a ∧
      m.blocks[a.block]? = some (some x) ∧
        x.phase = Phase.constructing ∧
          (∀ (name : String) (v : Value),
              (name, v) ∈ m.memberActions obj →
                ∃ y, v = Value.loc y ∧ a.block < y.block ∧ Lifetime.Contained m a.block y.block) ∧
            have next :=
              List.map
                (fun x =>
                  match x with
                  | (name, v) => Instr.destroy name v)
                (m.fieldActions x.fields);
            have dst := State.live (next ++ Instr.endObject obj :: Instr.propagate ex :: k) vs m;
            Ledger.Walk p Policy.all (State.live (Instr.propagate ex :: Instr.register d obj :: k) vs m) [] dst ∧
              CoreLife.SafeCut p w dst

Theseus.CoreLife.Accepted.dispatch {p : Program} {m : Memory} {k : Code} {vs : Stack} {w : List Ledger.Event}
  {t : State} {d : String} {obj : Value} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.destroy d obj :: k) vs m))
  (named : d.isEmpty = false) (step : Step p Policy.all (State.live (Instr.destroy d obj :: k) vs m) t) :
  ∃ a x l out b c,
    obj = Value.loc a ∧
      m.blocks[a.block]? = some (some x) ∧
        x.phase = Phase.live ∧
          t = State.live l vs out ∧
            out.blocks[a.block]? =
                some
                  (some
                    { storage := x.storage, phase := Phase.destroying, localDecl := x.localDecl, owedAt := x.owedAt,
                      generation := x.generation, ty := x.ty, size := x.size, fill := x.fill, cells := x.cells,
                      scalarPrefix := x.scalarPrefix, variants := x.variants, fields := x.fields,
                      position := x.position, destructor := x.destructor, recordBytes := x.recordBytes,
                      elements := x.elements, pending := x.pending, arraySite := x.arraySite, rowSite := x.rowSite,
                      whole := x.whole, derivedRoot := x.derivedRoot, zeroed := x.zeroed }) ∧
              have ticket := { addr := a, generation := x.generation, dtor := d };
              Ledger.observe (State.live (Instr.destroy d obj :: k) vs m) t = [Ledger.Event.automatic ticket] ∧
                Ledger.replay Ledger.empty w = some b ∧
                  CoreLife.Invariant (w ++ [Ledger.Event.automatic ticket]) t c ∧
                    ¬(a, x.generation) ∈ List.filterMap Ledger.Event.entry w ∧
                      (b.members = ticket :: c.members ∧ c.roots = b.roots ∧ ticket.Eligible m ∨
                        b.members = [] ∧
                          b.roots = { ticket := ticket, phase := Phase.live, members := c.members } :: c.roots ∧
                            x.generation = Ledger.reservations w a ∧
                              Ledger.latest w a = some x.generation ∧
                                Ledger.Captured w { ticket := ticket, phase := Phase.live, members := c.members } ∧
                                  Ledger.Chronological w c.members)

Theseus.CoreLife.Accepted.release {p : Program} {m : Memory} {k : Code} {vs : Stack} {w : List Ledger.Event} {t : State}
  {r : Nat} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.endObject (Value.loc { block := r }) :: k) vs m))
  (root : Owned.Root m r)
  (st : Step p Policy.all (State.live (Instr.endObject (Value.loc { block := r }) :: k) vs m) t) :
  ∃ out,
    t = State.live k vs out ∧
      (∀ (j : Nat), Lifetime.Contained m r j → out.blocks[j]? = some none) ∧
        ∀ (i : Nat), Owned.Root m i → i ≠ r → Owned.Preserved m out i
```

## Replacement and observation

```lean
Theseus.CoreLife.Accepted.explicit {p : Program} {m : Memory} {i : Info} {k : Code} {vs : Stack} {id name : String}
  {t : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t) :
  ∃ key old during code out,
    t = State.live code vs out ∧
      m.lookup id = Except.ok (Value.loc key.addr) ∧
        key.name = name ∧
          (Memory.ClassTarget p m id name key ∨ Memory.NestedTarget p m id name key) ∧
            m.blocks[key.addr.block]? = some (some old) ∧
              old.phase = Phase.live ∧
                m.beginDestruction (Value.loc key.addr) = Except.ok during ∧
                  during.scopes = m.scopes ∧
                    (out = during ∨ Ledger.Caller during out) ∧
                      out.blocks[key.addr.block]? =
                          some
                            (some
                              { storage := old.storage, phase := Phase.destroying, localDecl := old.localDecl,
                                owedAt := old.owedAt, generation := old.generation, ty := old.ty, size := old.size,
                                fill := old.fill, cells := old.cells, scalarPrefix := old.scalarPrefix,
                                variants := old.variants, fields := old.fields, position := old.position,
                                destructor := old.destructor, recordBytes := old.recordBytes, elements := old.elements,
                                pending := old.pending, arraySite := old.arraySite, rowSite := old.rowSite,
                                whole := old.whole, derivedRoot := old.derivedRoot, zeroed := old.zeroed }) ∧
                        CoreLife.SamePosition w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t
                          (Ledger.Event.explicit key.addr old.generation) key.addr old.generation Phase.live
                          old.generation Phase.destroying

Theseus.CoreLife.Accepted.reservation {p : Program} {m : Memory} {i : Info} {k : Code} {vs : Stack} {id name : String}
  {e : Expr} {t : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.eval (Expr.placeClass i id name e) :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.eval (Expr.placeClass i id name e) :: k) vs m) t) :
  ∃ key out old,
    t = State.live (Instr.eval e :: Instr.commitClass i key :: k) vs out ∧
      Ledger.Reservation p m out id name key old ∧
        old.phase = Phase.ended ∧
          CoreLife.SamePosition w (State.live (Instr.eval (Expr.placeClass i id name e) :: k) vs m) t
            (Ledger.Event.reserved key.addr (old.generation + 1)) key.addr old.generation Phase.ended
            (old.generation + 1) Phase.reserved

Theseus.CoreLife.Accepted.constructor_entry {p : Program} {m : Memory} {key : ClassKey} {i j : Info} {k : Code}
  {vs : Stack} {t : State} {w : List Ledger.Event} {ctor : String} {order : List Nat} (h : CoreLife.Accepted p)
  (path :
    Ledger.Walk p Policy.all (initial p) w
      (State.live (Instr.construct i ctor order :: Instr.commitClass j key :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.construct i ctor order :: Instr.commitClass j key :: k) vs m) t) :
  ∃ mid old code out,
    t = State.live code (gather order vs).snd out ∧
      Ledger.RetainedSlot p m mid key old (Memory.ClassAction.start false) ∧
        old.phase = Phase.reserved ∧
          Ledger.Building out key.addr old.generation ∧
            CoreLife.SamePosition w (State.live (Instr.construct i ctor order :: Instr.commitClass j key :: k) vs m) t
              (Ledger.Event.started key.addr old.generation) key.addr old.generation Phase.reserved old.generation
              Phase.constructing

Theseus.CoreLife.Accepted.publication {p : Program} {m : Memory} {key : ClassKey} {i : Info} {k : Code} {vs : Stack}
  {t : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.commitClass i key :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.commitClass i key :: k) vs m) t) :
  ∃ out old,
    t = State.live k (Value.ptr key.addr :: vs) out ∧
      Ledger.Publication p m out key old ∧
        CoreLife.SamePosition w (State.live (Instr.commitClass i key :: k) vs m) t
          (Ledger.Event.published key.addr old.generation) key.addr old.generation Phase.constructing old.generation
          Phase.live

Theseus.CoreLife.Accepted.retirement {p : Program} {m : Memory} {key : ClassKey} {i : Info} {k : Code} {vs : Stack}
  {t : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.retireClass i key :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.retireClass i key :: k) vs m) t) :
  (∃ out old,
      t = State.live k vs out ∧
        Ledger.Retirement p m out key old i.atLoc ∧
          Ledger.observe (State.live (Instr.retireClass i key :: k) vs m) t =
            [Ledger.Event.retired key.addr old.generation]) ∨
    ∃ ids x,
      Memory.NestedSlot p m key.id key.name key ids ∧
        m.blocks[key.addr.block]? = some (some x) ∧
          (x.phase = Phase.reserved ∨ x.phase = Phase.constructing ∨ x.phase = Phase.destroying) ∧
            t = State.live (retainedCleanup m i key k) vs m ∧
              Ledger.observe (State.live (Instr.retireClass i key :: k) vs m) t = []

Theseus.CoreLife.Accepted.finish_retirement {p : Program} {m : Memory} {key : ClassKey} {i : Info} {k : Code}
  {vs : Stack} {t : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.finishClass i key :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.finishClass i key :: k) vs m) t) :
  ∃ out old,
    t = State.live k vs out ∧
      Ledger.Retirement p m out key old i.atLoc ∧
        Ledger.observe (State.live (Instr.finishClass i key :: k) vs m) t =
          [Ledger.Event.retired key.addr old.generation]

Theseus.CoreLife.Accepted.lexical_exit {p : Program} {w v : List Ledger.Event} {t : State} {n : Int}
  (h : CoreLife.Accepted p) (path : Ledger.Walk p Policy.all (initial p) w t)
  (suffix : Ledger.Walk p Policy.all t v (State.final (Outcome.normal n))) :
  ∃ b,
    CoreLife.Invariant w t b ∧
      ∀ (r : Ledger.Root),
        r ∈ b.roots →
          ∃ before after s d,
            v = before ++ Ledger.Event.automatic s.ticket :: after ∧
              Ledger.replay Ledger.empty (w ++ before) = some d ∧
                d.roots.head? = some s ∧
                  d.members = [] ∧
                    s.phase = Phase.live ∧
                      Ledger.Successor r s ∧
                        s.ticket.generation = Ledger.reservations (w ++ before) r.ticket.addr ∧
                          Ledger.latest (w ++ before) r.ticket.addr = some s.ticket.generation ∧
                            (r.phase = Phase.ended → r.ticket.generation < s.ticket.generation) ∧
                              Ledger.Captured (w ++ before) s ∧ Ledger.Chronological (w ++ before) s.members

Theseus.CoreLife.Accepted.repaired_exit {p : Program} {t : State} {w v : List Ledger.Event} {m : Memory} {k : Code}
  {vs : Stack} {i : Info} {id name : String} {n : Int} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t)
  (suffix : Ledger.Walk p Policy.all t v (State.final (Outcome.normal n))) :
  ∃ a g u z r d,
    m.lookup id = Except.ok (Value.loc a) ∧
      CoreLife.SamePosition w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t
          (Ledger.Event.explicit a g) a g Phase.live g Phase.destroying ∧
        v = u ++ Ledger.Event.automatic r.ticket :: z ∧
          r.ticket.addr = a ∧
            g < r.ticket.generation ∧
              r.ticket.generation = g + Ledger.reservations u a ∧
                Ledger.Event.published a r.ticket.generation ∈ u ∧
                  have before := w ++ [Ledger.Event.explicit a g] ++ u;
                  Ledger.replay Ledger.empty before = some d ∧
                    d.roots.head? = some r ∧
                      d.members = [] ∧
                        r.phase = Phase.live ∧
                          Ledger.latest before a = some r.ticket.generation ∧
                            Ledger.Captured before r ∧ Ledger.Chronological before r.members

Theseus.CoreLife.Accepted.explicit_protocol {p : Program} {t : State} {w v : List Ledger.Event} {n : Int}
  {id name : String} {i : Info} {m : Memory} {k : Code} {vs : Stack} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m))
  (step : Step p Policy.all (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t)
  (suffix : Ledger.Walk p Policy.all t v (State.final (Outcome.normal n))) :
  ∃ a g d pre mid u z last tail,
    m.lookup id = Except.ok (Value.loc a) ∧
      w = pre ++ Ledger.Event.registered { addr := a, generation := 0, dtor := d } false :: mid ∧
        Ledger.Protocol a 0 Phase.live (List.filter (Ledger.rootEvent a) mid) g Phase.live ∧
          CoreLife.SamePosition w (State.live (Instr.eval (Expr.endClass i id name) :: k) vs m) t
              (Ledger.Event.explicit a g) a g Phase.live g Phase.destroying ∧
            v = u ++ Ledger.Event.automatic { addr := a, generation := last, dtor := d } :: z ∧
              List.filter (Ledger.rootEvent a) u = Ledger.Event.retired a g :: tail ∧
                Ledger.Protocol a g Phase.ended tail last Phase.live ∧ g < last ∧ last = g + Ledger.reservations tail a

Theseus.CoreLife.Accepted.root_protocol {p : Program} {s : State} {w : List Ledger.Event} (h : CoreLife.Accepted p)
  (path : Ledger.Walk p Policy.all (initial p) w s) :
  ∃ b,
    CoreLife.Invariant w s b ∧
      ∀ (r : Ledger.Root),
        r ∈ b.roots →
          (∃ pre mid,
              w =
                  pre ++
                    Ledger.Event.registered { addr := r.ticket.addr, generation := 0, dtor := r.ticket.dtor } false ::
                      mid ∧
                Ledger.Protocol r.ticket.addr 0 Phase.live (List.filter (Ledger.rootEvent r.ticket.addr) mid)
                  r.ticket.generation r.phase) ∧
            ∀ {v : List Ledger.Event} {n : Int},
              Ledger.Walk p Policy.all s v (State.final (Outcome.normal n)) →
                ∃ mid post last,
                  v =
                      mid ++
                        Ledger.Event.automatic { addr := r.ticket.addr, generation := last, dtor := r.ticket.dtor } ::
                          post ∧
                    Ledger.Protocol r.ticket.addr r.ticket.generation r.phase
                      (List.filter (Ledger.rootEvent r.ticket.addr) mid) last Phase.live

Theseus.Ledger.replay_since_registration {w : List Ledger.Event} {b : Ledger.Book} {r : Ledger.Root}
  (past : Ledger.replay Ledger.empty w = some b) (mem : r ∈ b.roots) :
  ∃ pre mid,
    w = pre ++ Ledger.Event.registered { addr := r.ticket.addr, generation := 0, dtor := r.ticket.dtor } false :: mid ∧
      Ledger.Protocol r.ticket.addr 0 Phase.live (List.filter (Ledger.rootEvent r.ticket.addr) mid) r.ticket.generation
        r.phase

Theseus.Ledger.replay_to_exit {w v : List Ledger.Event} {b c : Ledger.Book} {r : Ledger.Root} {n : Int}
  (past : Ledger.replay Ledger.empty w = some b) (mem : r ∈ b.roots) (rest : Ledger.replay b v = some c)
  (ok : Ledger.valid c (State.final (Outcome.normal n)) = true) :
  ∃ mid post last,
    v = mid ++ Ledger.Event.automatic { addr := r.ticket.addr, generation := last, dtor := r.ticket.dtor } :: post ∧
      Ledger.Protocol r.ticket.addr r.ticket.generation r.phase (List.filter (Ledger.rootEvent r.ticket.addr) mid) last
        Phase.live

Theseus.Ledger.Protocol.retry {a : Addr} {g : Nat} {w : List Ledger.Event} {j : Nat}
  (h : Ledger.Protocol a g Phase.ended w j Phase.live) :
  ∃ tail,
    w = Ledger.Event.reserved a (g + 1) :: Ledger.Event.retired a (g + 1) :: tail ∧
        Ledger.Protocol a (g + 1) Phase.ended tail j Phase.live ∨
      w = Ledger.Event.reserved a (g + 1) :: Ledger.Event.started a (g + 1) :: Ledger.Event.retired a (g + 1) :: tail ∧
          Ledger.Protocol a (g + 1) Phase.ended tail j Phase.live ∨
        w =
            Ledger.Event.reserved a (g + 1) ::
              Ledger.Event.started a (g + 1) :: Ledger.Event.published a (g + 1) :: tail ∧
          Ledger.Protocol a (g + 1) Phase.live tail j Phase.live

Theseus.Ledger.Protocol.finish {a : Addr} {g : Nat} {w : List Ledger.Event} {j : Nat}
  (h : Ledger.Protocol a g Phase.destroying w j Phase.live) :
  ∃ tail, w = Ledger.Event.retired a g :: tail ∧ Ledger.Protocol a g Phase.ended tail j Phase.live ∧ g < j

Theseus.Ledger.Protocol.count {a : Addr} {g j : Nat} {ph q : Phase} {w : List Ledger.Event}
  (h : Ledger.Protocol a g ph w j q) : j = g + Ledger.reservations w a

Theseus.CoreLife.Accepted.layout {p : Program} {w v : List Ledger.Event} {m n : Memory} {k l : Code} {vs us : Stack}
  (h : CoreLife.Accepted p) (prior : Ledger.Walk p Policy.all (initial p) w (State.live k vs m))
  (part : Ledger.Walk p Policy.all (State.live k vs m) v (State.live l us n)) : Owned.Layout m n

Theseus.CoreLife.Accepted.saved {p : Program} {t : State} {w v : List Ledger.Event} {m n : Memory} {k l : Code}
  {vs us : Stack} {i : Info} {key : ClassKey} {fs : List Member} {j : Nat} (h : CoreLife.Accepted p)
  (prior : Ledger.Walk p Policy.all (initial p) w (State.live k vs m))
  (oldPath : Owned.Route m key.addr.block fs j Ty.int)
  (part : Ledger.Walk p Policy.all (State.live k vs m) v (State.live (Instr.commitClass i key :: l) us n))
  (step : Step p Policy.all (State.live (Instr.commitClass i key :: l) us n) t) :
  ∃ out x,
    t = State.live l (Value.ptr key.addr :: us) out ∧
      (∀ (id : String), out.lookup id = n.lookup id) ∧
        out.lookup key.id = Except.ok (Value.loc key.addr) ∧
          Owned.Route out key.addr.block fs j Ty.int ∧
            List.foldlM out.member (Value.loc key.addr) (List.map Member.id fs) = Except.ok (Value.loc { block := j }) ∧
              out.deref (Value.ptr { block := j }) = Except.ok (Value.loc { block := j }) ∧
                out.blocks[j]? = some (some x) ∧
                  x.phase = Phase.live ∧
                    x.generation = Ledger.reservations (w ++ v) key.addr ∧
                      ∀ (z : Int),
                        x.cells.getD 0 x.fill = Value.num z →
                          out.load (Value.loc { block := j }) = Except.ok (Value.num z)

Theseus.Owned.Roster.gap_member {m : Memory} {r : Ledger.Root} (ro : Owned.Roster m r) (fm : Owned.Forest m)
  (pres : Ledger.Root.Present m r) (gap : r.phase = Phase.ended ∨ r.phase = Phase.reserved) (id : String) :
  m.member (Value.loc r.ticket.addr) id = Except.error (Fault.ub "object outside its lifetime")

Theseus.CoreLife.Accepted.read {p : Program} {m : Memory} {k : Code} {vs : Stack} {a : Addr} {w : List Ledger.Event}
  {i : Info} {t : State} (h : CoreLife.Accepted p)
  (run : Ledger.Walk p Policy.all (initial p) w (State.live (Instr.cast i "LValueToRValue" :: k) (Value.loc a :: vs) m))
  (st : Step p Policy.all (State.live (Instr.cast i "LValueToRValue" :: k) (Value.loc a :: vs) m) t) :
  ∃ x v,
    m.blocks[a.block]? = some (some x) ∧
      Memory.cellPhase x a.index = Phase.live ∧
        a.index < x.size ∧ m.load (Value.loc a) = Except.ok v ∧ t = State.live k (v :: vs) m

Theseus.CoreLife.Invariant.corresponding {m : Memory} {k : Code} {vs : Stack} {a : Addr} {w : List Ledger.Event}
  {b : Ledger.Book} {r : Ledger.Root} {x : Block} (h : CoreLife.Invariant w (State.live k vs m) b) (mem : r ∈ b.roots)
  (ph : r.phase = Phase.live) (path : Owned.Owns m r.ticket.addr.block a.block)
  (found : m.blocks[a.block]? = some (some x)) :
  x.generation = Ledger.reservations w r.ticket.addr ∧ Ledger.latest w r.ticket.addr = some x.generation
```

## Families over lists of syntax

```lean
Theseus.CoreLife.Repair.accepted (xs : List Bool) : CoreLife.Accepted (CoreLife.Repair.program xs)

Theseus.CoreLife.Repair.exact (xs : List Bool) (w : List Ledger.Event) (o : Outcome) :
  Ledger.Walk (CoreLife.Repair.program xs) Policy.all (initial (CoreLife.Repair.program xs)) w (State.final o) ↔
    w = CoreLife.Repair.word xs ∧ o = Outcome.normal 0

Theseus.CoreLife.Repair.two_failures :
  Ledger.Walk (CoreLife.Repair.program [true, false]) Policy.all (initial (CoreLife.Repair.program [true, false]))
    (CoreLife.Repair.initialEvents ++
        [Ledger.Event.reserved CoreLife.Repair.address 1, Ledger.Event.retired CoreLife.Repair.address 1,
          Ledger.Event.reserved CoreLife.Repair.address 2, Ledger.Event.retired CoreLife.Repair.address 2] ++
      CoreLife.Repair.finalEvents 2)
    (State.final (Outcome.normal 0))

Theseus.CoreLife.Repair.Choice.competing_repairs (xs : List Bool) :
  CoreLife.Accepted (CoreLife.Repair.Choice.input xs) ∧
    (∀ {w : List Ledger.Event} {s : State},
        Ledger.Walk (CoreLife.Repair.Choice.input xs) Policy.all (initial (CoreLife.Repair.Choice.input xs)) w s →
          CoreLife.SafeCut (CoreLife.Repair.Choice.input xs) w s) ∧
      CoreLife.Repair.Choice.trace xs true ≠ CoreLife.Repair.Choice.trace xs false ∧
        Ledger.Walk (CoreLife.Repair.Choice.input xs) Policy.all (initial (CoreLife.Repair.Choice.input xs))
            (CoreLife.Repair.Choice.trace xs true) (State.final (Outcome.normal 0)) ∧
          Ledger.Walk (CoreLife.Repair.Choice.input xs) Policy.all (initial (CoreLife.Repair.Choice.input xs))
            (CoreLife.Repair.Choice.trace xs false) (State.final (Outcome.normal 1))

Theseus.CoreLife.Repair.Choice.exact (xs : List Bool) (w : List Ledger.Event) (o : Outcome) :
  Ledger.Walk (CoreLife.Repair.Choice.input xs) Policy.all (initial (CoreLife.Repair.Choice.input xs)) w
      (State.final o) ↔
    ∃ b, w = CoreLife.Repair.Choice.trace xs b ∧ o = CoreLife.Repair.Choice.result b

Theseus.CoreLife.Repair.Choice.counted {xs : List Bool} {w : List Ledger.Event} {o : Outcome}
  (path :
    Ledger.Walk (CoreLife.Repair.Choice.input xs) Policy.all (initial (CoreLife.Repair.Choice.input xs)) w
      (State.final o)) :
  ∃ g,
    (o = Outcome.normal 0 ∧ g = xs.length + 1 ∨ o = Outcome.normal 1 ∧ g = xs.length + 2) ∧
      Ledger.reservations w CoreLife.Repair.address = g ∧
        List.filterMap Ledger.Event.publication w = [(CoreLife.Repair.address, 0), (CoreLife.Repair.address, g)] ∧
          List.filterMap Ledger.Event.entry w = [(CoreLife.Repair.address, 0), (CoreLife.Repair.address, g)]

Theseus.CoreLife.Straight.join {p : Program} {x y : CoreLife.Point} {w : List Ledger.Event}
  (live : ∃ k vs m, x.state = State.live k vs m) (ok : CoreLife.Point.ok CoreLife.checks x = true)
  (someEdge : (CoreLife.outgoing p x.state).isEmpty = false)
  (arms :
    ∀ (t : State),
      t ∈ CoreLife.outgoing p x.state →
        ∃ a,
          CoreLife.Point.next CoreLife.checks x t = some a ∧
            Ledger.observe x.state t = [] ∧ CoreLife.Straight p a w y) :
  CoreLife.Straight p x w y

Theseus.CoreLife.Repair.Join.permitted_order (body : Stmt) (g : Nat) (b : Bool) (tail : Stmt) (first : Bool) :
  Step (CoreLife.Repair.Choice.withHandler body) Policy.all (CoreLife.Repair.Join.splitPoint g b tail).state
      (CoreLife.Repair.Join.order g b tail first).state ↔
    b = false ∨ first = true

Theseus.CoreLife.Repair.Join.joins (body : Stmt) (g : Nat) (bs : List Bool) :
  CoreLife.Straight (CoreLife.Repair.Choice.withHandler body)
    (CoreLife.Repair.Choice.enter g (CoreLife.Repair.Join.chain bs)) (CoreLife.Repair.failedEvents g bs)
    (CoreLife.Repair.Choice.enter (g + bs.length) CoreLife.Repair.Choice.choose)

Theseus.CoreLife.Repair.Join.schedules (xs : List Bool) (pick : Nat → Bool) (last : Bool) :
  CoreLife.Repair.Join.Samples (CoreLife.Repair.Join.exampleProgram xs) 0
    (initial (CoreLife.Repair.Join.exampleProgram xs)) (CoreLife.Repair.Join.values pick 0 xs)
    (State.final (CoreLife.Repair.Choice.result last))

Theseus.CoreLife.Repair.Join.repeated_choices (xs : List Bool) :
  CoreLife.Accepted (CoreLife.Repair.Join.exampleProgram xs) ∧
    (∀ {w : List Ledger.Event} {s : State},
        Ledger.Walk (CoreLife.Repair.Join.exampleProgram xs) Policy.all
            (initial (CoreLife.Repair.Join.exampleProgram xs)) w s →
          CoreLife.SafeCut (CoreLife.Repair.Join.exampleProgram xs) w s) ∧
      (∀ (pick : Nat → Bool) (last : Bool),
          CoreLife.Repair.Join.Samples (CoreLife.Repair.Join.exampleProgram xs) 0
            (initial (CoreLife.Repair.Join.exampleProgram xs)) (CoreLife.Repair.Join.values pick 0 xs)
            (State.final (CoreLife.Repair.Choice.result last))) ∧
        ∀ (w : List Ledger.Event) (o : Outcome),
          Ledger.Walk (CoreLife.Repair.Join.exampleProgram xs) Policy.all
              (initial (CoreLife.Repair.Join.exampleProgram xs)) w (State.final o) ↔
            ∃ b, w = CoreLife.Repair.Choice.trace xs b ∧ o = CoreLife.Repair.Choice.result b

Theseus.OwnedExample.accepted (xs : List Bool) : CoreLife.Accepted (OwnedExample.program xs)

Theseus.OwnedExample.outer_frame (xs : List Bool) :
  ∃ k l u v,
    Ledger.Walk (OwnedExample.program xs) Policy.all (initial (OwnedExample.program xs)) u
        (State.live k [] OwnedExample.built) ∧
      Ledger.Walk (OwnedExample.program xs) Policy.all (State.live k [] OwnedExample.built) v
          (State.live l [] OwnedExample.recovered) ∧
        Owned.Preserved OwnedExample.built OwnedExample.recovered OwnedExample.rootId ∧
          Owned.Root OwnedExample.built OwnedExample.rootId ∧
            Owned.Root OwnedExample.recovered OwnedExample.rootId ∧
              OwnedExample.recovered.scheduled { block := OwnedExample.rootId } "dropPair" = true

Theseus.OwnedExample.outer_frame_at (xs : List Bool) {k : List Instr} {vs : List Value} {m : Memory}
  (pre : Reaches (OwnedExample.program xs) Policy.all (OwnedExample.rollbackStart xs) (State.live k vs m))
  (post : Reaches (OwnedExample.program xs) Policy.all (State.live k vs m) (OwnedExample.rollbackEnd xs)) :
  Owned.Preserved OwnedExample.built m OwnedExample.rootId ∧
    Owned.Root m OwnedExample.rootId ∧
      m.scheduled { block := OwnedExample.rootId } "dropPair" = true ∧
        m.memberActions (Value.loc { block := OwnedExample.rootId }) =
          [("dropLeaf", Value.loc { block := OwnedExample.rootId + 2 }),
            ("dropLeaf", Value.loc { block := OwnedExample.rootId + 1 })]

Theseus.OwnedExample.local_catches (xs : List Bool) :
  Reaches (OwnedExample.program xs) Policy.all (initial (OwnedExample.program xs)) (OwnedExample.rollbackStart xs) ∧
    ∃ r l,
      r.loc ≠ l.loc ∧
        r.loc ≠ OwnedExample.original.loc ∧
          l.loc ≠ OwnedExample.original.loc ∧
            OwnedExample.Occurs (OwnedExample.program xs) (OwnedExample.rollbackStart xs) (OwnedExample.rollbackEnd xs)
              (OwnedExample.localEvents r l)

Theseus.OwnedExample.exact (xs : List Bool) :
  ∃ word,
    List.filterMap Ledger.Event.entry word = OwnedExample.entries ∧
      ∀ (w : List Ledger.Event) (o : Outcome),
        Ledger.Walk (OwnedExample.program xs) Policy.all (initial (OwnedExample.program xs)) w (State.final o) ↔
          w = word ∧ o = Outcome.normal 1
```

## Translated programs

```lean
Theseus.Fixture.retry_verified : Fixture.Verified Fixture.retry Fixture.retrySet

Theseus.Fixture.ordered_verified : Fixture.Verified Fixture.ordered Fixture.orderedSet

Theseus.Fixture.escape_verified : Fixture.Verified Fixture.escape Fixture.escapeSet

Theseus.Fixture.gap_rejected : ¬CoreLife.Accepted Fixture.gap

Theseus.Fixture.gap_unsafe : OutcomeOf Fixture.gap Fixture.diagnostic ∧ ¬CoreLife.Accepted Fixture.gap

Theseus.Fixture.retry_fork :
  ∃ r t u common vl wr,
    Ledger.Walk Fixture.retry Policy.all (initial Fixture.retry) common r ∧
      CoreLife.SafeCut Fixture.retry common r ∧
        t ≠ u ∧
          Step Fixture.retry Policy.all r t ∧
            Step Fixture.retry Policy.all r u ∧
              Ledger.Walk Fixture.retry Policy.all t vl (State.final (Outcome.normal 123)) ∧
                Ledger.Walk Fixture.retry Policy.all u wr (State.final (Outcome.normal 1425)) ∧
                  Fixture.ledger Fixture.straight = common ++ (Ledger.observe r t ++ vl) ∧
                    Fixture.ledger Fixture.repaired = common ++ (Ledger.observe r u ++ wr)

Theseus.Fixture.retry_both {w : List Fixture.Fact} {o : Outcome}
  (path : Fixture.Walk Fixture.retry (initial Fixture.retry) w (State.final o)) : Fixture.BothOwned Fixture.retry w o

Theseus.Fixture.ordered_both {w : List Fixture.Fact} {o : Outcome}
  (path : Fixture.Walk Fixture.ordered (initial Fixture.ordered) w (State.final o)) :
  Fixture.BothOwned Fixture.ordered w o

Theseus.Fixture.escape_both {w : List Fixture.Fact} {o : Outcome}
  (path : Fixture.Walk Fixture.escape (initial Fixture.escape) w (State.final o)) : Fixture.BothOwned Fixture.escape w o

Theseus.Fixture.retry_before_throw {w : List Fixture.Fact}
  (h : Fixture.Walk Fixture.retry (initial Fixture.retry) w (State.final (Outcome.normal 1425))) :
  Fixture.TagBeforeThrow Fixture.retry w (Outcome.normal 1425)

Theseus.Fixture.escape_before_throw {w : List Fixture.Fact}
  (h : Fixture.Walk Fixture.escape (initial Fixture.escape) w (State.final Fixture.termination)) :
  Fixture.TagBeforeThrow Fixture.escape w Fixture.termination

Theseus.Fixture.gap_before_throw {w : List Fixture.Fact}
  (h : Fixture.Walk Fixture.gap (initial Fixture.gap) w (State.final Fixture.diagnostic)) :
  Fixture.TagBeforeThrow Fixture.gap w Fixture.diagnostic

Theseus.Fixture.retry_entries {v : List Ledger.Event} {o : Outcome}
  (h : Ledger.Walk Fixture.retry Policy.all (initial Fixture.retry) v (State.final o)) :
  Fixture.entries v = Fixture.visits Fixture.x 0 ++ Fixture.visits Fixture.y 0 ++ Fixture.visits Fixture.x 1 ∨
    Fixture.entries v =
      Fixture.visits Fixture.x 0 ++ [(Fixture.x.marker, 1)] ++ Fixture.visits Fixture.y 0 ++ Fixture.visits Fixture.x 2

Theseus.Fixture.retry_pointer {w : List Fixture.Fact} {o : Outcome}
  (h : Fixture.Walk Fixture.retry (initial Fixture.retry) w (State.final o)) :
  Fixture.Fact.address Fixture.tag ∈ w ∧
    (o = Outcome.normal 123 ∧ Fixture.Reads Fixture.retry (initial Fixture.retry) w (State.final o) Fixture.tag 1 3 ∨
      o = Outcome.normal 1425 ∧ Fixture.Reads Fixture.retry (initial Fixture.retry) w (State.final o) Fixture.tag 2 5)

Theseus.Fixture.ordered_pointer {w : List Fixture.Fact} {o : Outcome}
  (h : Fixture.Walk Fixture.ordered (initial Fixture.ordered) w (State.final o)) :
  Fixture.Fact.address Fixture.tag ∈ w ∧
    Fixture.Reads Fixture.ordered (initial Fixture.ordered) w (State.final o) Fixture.tag 1 3

Theseus.Fixture.escape_pointer {w : List Fixture.Fact}
  (h : Fixture.Walk Fixture.escape (initial Fixture.escape) w (State.final (Outcome.normal 123))) :
  Fixture.Fact.address Fixture.tag ∈ w ∧
    Fixture.Reads Fixture.escape (initial Fixture.escape) w (State.final (Outcome.normal 123)) Fixture.tag 1 3

Theseus.Fixture.escape_stop {w : List Fixture.Fact}
  (h : Fixture.Walk Fixture.escape (initial Fixture.escape) w (State.final Fixture.termination)) :
  w = Fixture.rollback ++ [Fixture.Fact.escaping 8 Fixture.reason] ∧
    Fixture.entries (Fixture.ledger w) = Fixture.visits Fixture.x 0 ++ [(Fixture.x.marker, 1)] ∧
      ∃ i ty k vs m,
        have r := State.live (Instr.throwValue i ty :: k) (Value.num 8 :: vs) m;
        Reaches Fixture.escape Policy.all (initial Fixture.escape) r ∧
          Step Fixture.escape Policy.all r (State.final Fixture.termination)

Theseus.Fixture.retry_exact (w : List Fixture.Fact) (o : Outcome) :
  Fixture.Walk Fixture.retry (initial Fixture.retry) w (State.final o) ↔
    w = Fixture.straight ∧ o = Outcome.normal 123 ∨ w = Fixture.repaired ∧ o = Outcome.normal 1425

Theseus.Fixture.ordered_exact (w : List Fixture.Fact) (o : Outcome) :
  Fixture.Walk Fixture.ordered (initial Fixture.ordered) w (State.final o) ↔
    w = Fixture.straight ∧ o = Outcome.normal 123

Theseus.Fixture.escape_exact (w : List Fixture.Fact) (o : Outcome) :
  Fixture.Walk Fixture.escape (initial Fixture.escape) w (State.final o) ↔
    w = Fixture.straight ∧ o = Outcome.normal 123 ∨ w = Fixture.interrupted ∧ o = Fixture.termination

Theseus.Fixture.gap_exact (w : List Fixture.Fact) (o : Outcome) :
  Fixture.Walk Fixture.gap (initial Fixture.gap) w (State.final o) ↔
    w = Fixture.straight false ∧ o = Outcome.normal 123 ∨ w = Fixture.unrepaired ∧ o = Fixture.diagnostic

Theseus.Fixture.retry_outcomes (o : Outcome) :
  OutcomeOf Fixture.retry o ↔ o = Outcome.normal 123 ∨ o = Outcome.normal 1425

Theseus.Fixture.ordered_outcomes (o : Outcome) : OutcomeOf Fixture.ordered o ↔ o = Outcome.normal 123

Theseus.Fixture.escape_outcomes (o : Outcome) :
  OutcomeOf Fixture.escape o ↔ o = Outcome.normal 123 ∨ o = Fixture.termination

Theseus.Fixture.gap_outcomes (o : Outcome) : OutcomeOf Fixture.gap o ↔ o = Outcome.normal 123 ∨ o = Fixture.diagnostic
```

## Additional admissions and rejections

```lean
Theseus.CoreLife.Examples.direct_accepted : CoreLife.Accepted CoreLife.Examples.direct

Theseus.CoreLife.Examples.forked_accepted : CoreLife.Accepted CoreLife.Examples.forked

Theseus.CoreLife.Examples.rejected (p : Program) :
  p ∈
      [CoreLife.Examples.stale, CoreLife.Examples.missing, CoreLife.Examples.wrongType, CoreLife.Examples.unresolved,
        CoreLife.Examples.doubled, CoreLife.Examples.duplicateField, CoreLife.Examples.effect] →
    ¬CoreLife.Accepted p

Theseus.CoreLife.Examples.member_target :
  CoreLife.screen CoreLife.Examples.subobject = true ∧
    OutcomeOf CoreLife.Examples.subobject
        (Outcome.fault (Fault.unsupported "throw: expected a complete automatic class object")) ∧
      ¬CoreLife.Accepted CoreLife.Examples.subobject

Theseus.CoreLife.Examples.arithmetic :
  CoreLife.screen CoreLife.Examples.overflow = true ∧
    OutcomeOf CoreLife.Examples.overflow (Outcome.fault (Fault.ub "i: signed integer overflow")) ∧
      ¬CoreLife.Accepted CoreLife.Examples.overflow

Theseus.CoreLife.Examples.gap_access :
  CoreLife.Accepted (CoreLife.Examples.tagged []) ∧
    OutcomeOf CoreLife.Examples.stale (Outcome.fault (Fault.ub "i: object outside its lifetime")) ∧
      ¬CoreLife.Accepted CoreLife.Examples.stale

Theseus.CoreLife.Examples.wrong_rosters :
  CoreLife.Accepted (CoreLife.Examples.box CoreLife.Examples.populated) ∧
    (CoreLife.screen CoreLife.Examples.omitted = true ∧
        OutcomeOf CoreLife.Examples.omitted (Outcome.normal 0) ∧ ¬CoreLife.Accepted CoreLife.Examples.omitted) ∧
      CoreLife.screen CoreLife.Examples.captured = true ∧
        OutcomeOf CoreLife.Examples.captured (Outcome.normal 0) ∧ ¬CoreLife.Accepted CoreLife.Examples.captured

Theseus.CoreLife.Examples.other_order :
  CoreLife.screen (CoreLife.Examples.orderSensitive false) = true ∧
    Reaches (CoreLife.Examples.orderSensitive false) Policy.fixed (initial (CoreLife.Examples.orderSensitive false))
        (State.final (Outcome.normal 0)) ∧
      OutcomeOf (CoreLife.Examples.orderSensitive false) (Outcome.fault (Fault.ub "i: signed integer overflow")) ∧
        ¬CoreLife.Accepted (CoreLife.Examples.orderSensitive false) ∧
          CoreLife.Accepted (CoreLife.Examples.orderSensitive true)
```
