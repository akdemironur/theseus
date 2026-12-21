import CombinedClient

/-! The call of transfer_to sits inside a lexical scope. Its registrations
    are processed before observing the accumulator. Recover every prior
    block and retire all twelve spent slots before leaving the scope. -/
noncomputable section
namespace Combined
open Theseus Theseus.Library Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {b : Owner.Names} {W : Owner.View} {ctor : String}
  {m mid opened out cleaned : Memory} {k : Code} {vs : Stack} {γ : GName}

def writes (m : Memory) (i : Nat) := i = (src m).member ∨ i = (dst m).member
def events (b : Owner.Names) (m : Memory) := Owner.Client.disposed b (src m) (dst m)

private theorem separate (m : Memory) : (src m).root ≠ (dst m).root := by
  simp [src,dst]

private theorem prior (h : Started b W m opened) (change : Changes opened mid 1 (writes m))
    (dropD : Unique.Destroyed (dst m) (some (m.blocks.size+1)) mid cleaned)
    (dropS : Unique.Destroyed (src m) none cleaned out) {i : Nat} (lt : i < m.blocks.size) :
    out.blocks[i]? = m.blocks[i]? := by
  have before := h.size
  have moved := change.size
  have last := dropD.size
  rw [dropS.other i (by omega) (by simp [Unique.Site.ownsBlock,src]; omega),
    dropD.other i (by omega) (by simp [Unique.Site.ownsBlock,dst]; omega),
    change.same i (by omega) (by simp [writes,src,dst]; omega)]
  exact h.prior _ lt

private theorem holes (h : Started b W m opened) (change : Changes opened mid 1 (writes m))
    (dropD : Unique.Destroyed (dst m) (some (m.blocks.size+1)) mid cleaned)
    (dropS : Unique.Destroyed (src m) none cleaned out) (i : Nat)
    (lo : m.blocks.size ≤ i) (hi : i < out.blocks.size) :
    out.blocks[i]? = some none := by
  have before := h.size
  have moved := change.size
  have last := dropD.size
  rw [dropS.size] at hi
  by_cases localS : (src m).ownsBlock i
  · exact dropS.expired i (.inl localS)
  by_cases fresh : i = cleaned.blocks.size
  · exact fresh.symm ▸ dropS.retired
  rw [dropS.other i (by omega) (by simp [localS])]
  by_cases localD : (dst m).ownsBlock i
  · exact dropD.expired i (.inl localD)
  by_cases target : i = m.blocks.size+1
  · exact dropD.expired i (.inr (congrArg some target.symm))
  by_cases next : i = mid.blocks.size
  · exact next.symm ▸ dropD.retired
  rw [dropD.other i (by omega) (not_or.mpr ⟨localD,fun eq => target (Option.some.inj eq.symm)⟩)]
  by_cases old : i < opened.blocks.size
  · exact change.dead i (h.retired _ lo old localS localD target)
  exact change.retired i (by omega) (by omega)

theorem restore (h : Started b W m opened) (change : Changes opened mid 1 (writes m))
    (dropD : Unique.Destroyed (dst m) (some (m.blocks.size+1)) mid cleaned)
    (dropS : Unique.Destroyed (src m) none cleaned out) :
    out.leave = {out with scopes := m.scopes} ∧
    Changes m {out with scopes := m.scopes} 12 (fun _ => False) := by
  have size : out.blocks.size = m.blocks.size+12 := by
    rw [dropS.size,dropD.size,change.size,h.size]
  have dead := holes h change dropD dropS
  have same {i : Nat} (lt : i < m.blocks.size) := prior h change dropD dropS lt
  constructor
  · have sc := dropS.scopes.trans (dropD.scopes.trans (change.scopes.trans h.scopes))
    have expired (i : Nat) (gone : out.blocks[i]? = some none) :
        Memory.retire out.blocks.size out.blocks i = out.blocks := by
      cases out.blocks.size <;> simp [Memory.retire,gone]
    have d := dead (dst m).root (by simp [dst]) (by rw [size]; simp [dst])
    have s := dead (src m).root (by simp [src]) (by rw [size]; simp [src])
    simp only [Memory.leave,sc,Owner.Client.scope,List.foldl_cons,List.foldl_nil,d,s,
      Memory.expire,expired _ d,expired _ s]
  · exact ⟨rfl,size,dead,fun _ hb => (same (Array.getElem?_eq_some_iff.mp hb).choose).trans hb,
      fun _ b hb => ⟨b.cells,(same (Array.getElem?_eq_some_iff.mp hb).choose).trans hb⟩,
      fun _ lt _ => same lt⟩

private theorem queued (active : Owner.Client.Active W)
    (left : W.supports mid (src m) none) (right : W.supports mid (dst m) (some (m.blocks.size+1)))
    (sc : mid.scopes = Owner.Client.scope b (src m) (dst m) :: m.scopes) :
    To p (.live (.leave :: k) vs mid)
      (.live (.destroy b.destroy (.loc (dst m).loc) ::
        .destroy b.destroy (.loc (src m).loc) :: .expire :: k) vs mid) := by
  obtain ⟨_,l,ls⟩ := active.root left
  obtain ⟨_,r,rs⟩ := active.root right
  have eq (t : Unique.Site) : (Value.loc t.loc == Value.loc ⟨t.root,0⟩) = true := by
    change ((t.root == t.root) && true) = true
    simp
  have actions : mid.actions =
      [(b.destroy,.loc (dst m).loc),(b.destroy,.loc (src m).loc)] := by
    simp only [Memory.actions,sc,Owner.Client.scope,
      show (src m).loc.block = (src m).root by rfl,show (dst m).loc.block = (dst m).root by rfl,
      l,r,Option.join,Option.bind,id,Option.any,ls,rs,List.filter_cons,List.filter_nil]
    change Memory.interleaveExits [(dst m).root,(src m).root]
      [(b.destroy,.loc (dst m).loc),(b.destroy,.loc (src m).loc)] = _
    simp only [Memory.interleaveExits,eq,↓reduceIte]
  refine Segment.one ?_ rfl
  change [State.live (cleanupCode mid ++ k) _ _] = _
  rw [cleanupCode,actions]
  rfl

def restored (b : Owner.Names) (m : Memory) : Ensures :=
  fun e out ev => iprop(⌜e = .fall ∧ ev = events b m ∧ Changes m out 12 (fun _ => False)⌝)

/-- Process the receiver first, including the transferred asset. The
    empty source still needs its own destructor and both field slots. -/
theorem cleanup (ops : Owner.Client.Ops p b W) (active : Owner.Client.Active W)
    (destroy : Owner.Destroy p b.destroy W)
    (h : Started b W m opened) (change : Changes opened mid 1 (writes m))
    (left : W.supports mid (src m) none) (right : W.supports mid (dst m) (some (m.blocks.size+1)))
    (runtime : m.constantFloor = none) (room : mid.blocks.size + 2 ≤ 2^31) :
    Rule γ p (.live (.leave :: k) vs mid) mid
      iprop(W.own γ (src m) none ∗ W.own γ (dst m) (held m)) k vs (restored b m) := by
  intro hist post frame next
  apply (queued active left right (change.scopes.trans h.scopes)).wp
  let code := Instr.destroy b.destroy (.loc (src m).loc) :: .expire :: k
  have begin := destroy γ mid (dst m) (held m) code vs right (by omega)
  refine BIBase.Entails.trans ?_ ((begin.frame (W.own γ (src m) none)) hist post frame ?_)
  · iintro ⟨H,⟨S,D⟩,F⟩
    iframe
  intro e cleaned ev
  iintro ⟨H,⟨%facts,S⟩,F⟩
  obtain ⟨rfl,rfl,dropD⟩ := facts
  have safe : W.supports cleaned (src m) none := by
    apply ops.frame left
    intro i lt own
    apply dropD.other _ lt
    rcases own with own|bad
    · exact active.apart left right (separate m) own
    · contradiction
  have size := dropD.size
  have last := destroy γ cleaned (src m) none (.expire :: k) vs safe (by omega)
  simp only [resume,code]
  iapply last _ post frame (fun e out ev => by
    iintro ⟨H,%facts,F⟩
    obtain ⟨rfl,rfl,dropS⟩ := facts
    obtain ⟨leave,returned⟩ := restore h change dropD dropS
    have path : To p (.live (.expire :: k) vs out)
        (.live k vs {out with scopes := m.scopes}) := by
      rw [← leave]
      exact Segment.one rfl rfl
    have keep : heap γ out ⊢ heap γ {out with scopes := m.scopes} :=
      heap.transport (fun _ _ h => h) runtime
    have done := next .fall {out with scopes := m.scopes} (events b m)
    simp only [resume,restored,events,Owner.Client.disposed,List.append_assoc,List.cons_append,
      List.nil_append] at done ⊢
    ihave H := keep $$ H
    iapply path.wp done $$ [$H $F]
    ipureintro
    exact ⟨trivial,trivial,returned⟩) $$ [$H $S $F]

theorem nested (ops : Owner.Client.Ops p b W) (active : Owner.Client.Active W)
    (destroy : Owner.Destroy p b.destroy W) (declare : Declare p b ctor W)
    (zero : m.blocks[0]? = some none) (runtime : m.constantFloor = none)
    (ordinary : Object.Ordinary k) (room : m.blocks.size + 12 ≤ 2^31) :
    Rule γ p (.live (.exec (inner b ctor) :: k) vs m) m iprop(emp) k vs (restored b m) := by
  intro hist post frame next
  let body := Instr.exec (move.stmt b "d38" "d39") :: .leave :: k
  have enter : To p (.live (.exec (inner b ctor) :: k) vs m)
      (.live (.exec (first ctor) :: .exec (second ctor) :: body) vs m.enter) :=
    Arguments.block
  apply enter.wp
  refine BIBase.Entails.trans ?_
    (declare γ m body vs zero runtime ordinary (by omega) hist post frame ?_)
  · iintro ⟨H,E,F⟩
    iframe E F
    iapply heap.transport (m := m) (out := m.enter) (fun _ _ h => h) runtime $$ H
  intro e opened word
  unfold declared
  iintro ⟨H,⟨%facts,S,D⟩,F⟩
  obtain ⟨rfl,rfl,start⟩ := facts
  have untouched := (start.prior _ (Array.getElem?_eq_some_iff.mp zero).choose).trans zero
  have size := start.size
  have send := Owner.Client.send (k := .leave :: k) (vs := vs) (γ := γ)
    (x := held m) (y := none) ops move rfl (separate m) start.left start.right
    start.full start.empty untouched ordinary (by omega)
  simp only [resume,body,List.append_nil]
  simp only [show (src m).id = "d38" from rfl,show (dst m).id = "d39" from rfl] at send
  iapply send hist post frame (fun e mid ev => by
    simp only [Owner.Client.sent,Owner.source,Owner.destination,Owner.moves,held,
      Option.isSome_some,Option.isNone_none,Bool.and_self,↓reduceIte,Unique.targetOf,
      Option.map_some,Option.map_none,_root_.true_and]
    iintro ⟨H,⟨%facts,S,D⟩,F⟩
    obtain ⟨rfl,rfl,l,r,effect⟩ := facts
    have finish := cleanup (k := k) (vs := vs) (γ := γ)
      ops active destroy start effect l r runtime (by rw [effect.size]; omega)
    simp only [resume,List.append_nil]
    simp only [held] at finish
    iapply finish hist post frame next $$ [$H $S $D $F]) $$ [$H $S $D $F]

open Accumulator.Client (Names Plan Lifetime Check Local tail ending)
variable {S : Type} {V : Accumulator.View S} {a : Names} {post : Logic.Post}

def history (b : Owner.Names) : Word :=
  [.entered ⟨⟨11,0⟩,0,b.destroy⟩,.entered ⟨⟨6,0⟩,0,b.destroy⟩]
def last (a : Names) := Accumulator.Client.code a total.id total.getLoc [] tail
def afterTest (a : Names) (b : Owner.Names) (ctor : String) :=
  Instr.exec (inner b ctor) :: last a
def body (a : Names) (b : Owner.Names) (ctor : String) :=
  Instr.exec (test.stmt a total.id) :: afterTest a b ctor

theorem exactEvents (size : m.blocks.size = 6) : events b m = history b := by
  unfold events Owner.Client.disposed src dst Unique.Site.loc history
  rw [size]

theorem room : 1 + 4 + 1 + 9 + 1 + 2 + 1 ≤ 2^31 := by decide

/-- The final get and outer destructor run after both explicit entries.
    The accumulator's implicit cleanup contributes no further events. -/
theorem observe (ops : Accumulator.Spec p a.advance a.get V)
    (life : Lifetime p a V total 4) (support : V.supports out life.site)
    (change : Changes life.installed out 13 (V.writes life.site))
    (finish : Owner.Client.Finish p γ 7 19 (history b) post) :
    heap γ out ∗ V.own γ life.site 7 ⊢ wp p (.live (last a) [] out) (history b) post := by
  have read := Accumulator.Client.consume (γ := γ) (n := 7) (k := tail) (vs := []) (ts := [])
    (pos := total.getLoc) ops (life.binding.preserve change) support
    (by unfold Accumulator.Bound; decide) trivial (fun _ _ => rfl)
    (by rw [change.size,life.slots]; exact room)
  refine read.use ?_
  intro e m ev
  simp only [Accumulator.Client.result,Accumulator.Client.answer]
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,bound,live,effect⟩ := facts
  have all := change.trans effect.total
  have ret : To p (.live (.jump .ret :: tail) [.num 7] m)
      (.live (.leave :: ending) [.num 7] m) := Segment.one rfl rfl
  have close := life.leave γ ending [.num 7] m 7 _ (fun _ _ => rfl) bound live all
  have cleanup : heap γ m ∗ V.own γ life.site 7 ⊢
      wp p (.live (.leave :: ending) [.num 7] m) (history b) post := by
    refine close.use ?_
    intro e out ev
    iintro ⟨H,%facts⟩
    obtain ⟨rfl,rfl,scopes,size,empty⟩ := facts
    simp only [resume,List.append_nil]
    have done := finish out scopes (by rw [size,all.size,life.slots]; rfl) empty
    unfold Owner.Client.ending at done
    unfold ending
    iapply done $$ H
  simp only [resume,List.append_nil]
  iapply ret.wp cleanup $$ [$H $X]

theorem cross (ops : Accumulator.Spec p a.advance a.get V)
    (life : Lifetime p a V total 4) (stable : Stable V)
    (zero : life.installed.blocks[0]? = some none) (runtime : life.installed.constantFloor = none)
    (owner : Owner.Client.Ops p b W) (active : Owner.Client.Active W)
    (destroy : Owner.Destroy p b.destroy W) (declare : Declare p b ctor W)
    (support : V.supports m life.site) (advance : Changes life.installed m 1 (V.writes life.site))
    (finish : Owner.Client.Finish p γ 7 19 (history b) post) :
    heap γ m ∗ V.own γ life.site 7 ⊢ wp p (.live (afterTest a b ctor) [] m) [] post := by
  have size : m.blocks.size = 6 := by rw [advance.size,life.slots]
  have inside := nested (γ := γ) (k := last a) (vs := [])
    owner active destroy declare (advance.dead _ zero) (advance.runtime runtime)
    (fun _ _ => rfl) (by rw [size]; have := room; omega)
  refine BIBase.Entails.trans ?_ ((inside.frame (V.own γ life.site 7)).use ?_)
  · iintro ⟨H,X⟩
    iframe
  intro e out ev
  unfold restored
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,same⟩ := facts
  have next := observe ops life (stable support same)
    (advance.trans (same.widen (fun _ bad => bad.elim))) finish
  simp only [resume,List.nil_append,exactEvents size]
  iapply next $$ [$H $X]

/-- The first call produces both the integer and the physical effect
    used to bound the nested scope. Its false exit would enter the real
    rejection branch and cannot be treated as a successful call. -/
theorem advance (ops : Accumulator.Spec p a.advance a.get V)
    (life : Lifetime p a V total 4) (stable : Stable V)
    (zero : life.installed.blocks[0]? = some none) (runtime : life.installed.constantFloor = none)
    (owner : Owner.Client.Ops p b W) (active : Owner.Client.Active W)
    (destroy : Owner.Destroy p b.destroy W) (declare : Declare p b ctor W)
    (finish : Owner.Client.Finish p γ 7 19 (history b) post) :
    heap γ life.installed ∗ V.own γ life.site total.start ⊢
      wp p (.live (body a b ctor) [] life.installed) [] post := by
  let rest := afterTest a b ctor
  apply To.wp (test.enter a total.id rest)
  apply To.wp Arguments.call1
  apply To.wp (life.binding.eval false _ _)
  have ordinary := test.ordinary a total.id rest (fun _ _ => rfl)
  refine (ops.advance γ life.installed life.site total.start _ _ [] life.live
    (by unfold Accumulator.Bound; decide) ordinary (by rw [life.slots]; decide)).use ?_
  intro e m ev
  unfold Accumulator.result
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,_,support,change⟩ := facts
  have more := cross ops life stable zero runtime owner active destroy declare support
    (change.widen (fun _ w => w.2)) finish
  have pass := test.pass (p := p) (vs := []) (m := m) a total.id rest
  simp only [resume,List.nil_append,
    show Accumulator.response total.start = boolean test.accept from rfl,
    show Accumulator.next total.start = 7 from rfl]
  iapply pass.wp more $$ [$H $X]

def Entry (p : Program) (a : Names) (b : Owner.Names) (ctor : String) :=
  initial p = .live [.exec (main a b ctor),.endCall "main" .int] [] {}

theorem verify (entry : Entry p a b ctor) (ops : Accumulator.Spec p a.advance a.get V)
    (life : Lifetime p a V total 4) (stable : Stable V)
    (zero : life.installed.blocks[0]? = some none) (runtime : life.installed.constantFloor = none)
    (owner : Owner.Client.Ops p b W) (active : Owner.Client.Active W)
    (destroy : Owner.Destroy p b.destroy W) (declare : Declare p b ctor W) :
    Owner.Client.Complete p 7 19 (history b) := by
  intro γ post finish
  rw [entry]
  apply To.wp Arguments.block
  refine BIBase.Entails.trans of_scalar ?_
  refine BIBase.Entails.trans (heap.transport (m := {}) (out := ({} : Memory).enter)
    (fun _ _ h => h) rfl) ?_
  have init := life.declare γ (body a b ctor) [] (fun _ _ => rfl)
    (by unfold Accumulator.Bound; decide)
  refine BIBase.Entails.trans ?_ (init.use ?_)
  · iintro H
    iframe
  intro e m ev
  iintro ⟨H,⟨%facts,X⟩⟩
  obtain ⟨rfl,rfl,rfl⟩ := facts
  simp only [resume,List.nil_append]
  iapply advance ops life stable zero runtime owner active destroy declare finish $$ [$H $X]

#print axioms restore
#print axioms cleanup
#print axioms nested
#print axioms observe
#print axioms cross
#print axioms advance
#print axioms verify

end Combined
