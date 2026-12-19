import Theseus.Library.Mini.ClientRollback

/-! Once the caller restores unlimited credits it grows from an alias,
then relocates successfully. The original pointer bits stay in a frame,
without any claim that the old element is still live. -/
noncomputable section
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {c : Views} {g : File} {d : Owners} {q : State} {m : Memory} {x : Item}
  {γ : GName} {p : Program} {k : Code} {w : Word} {Φ : Post} {b : Budget} {R : Assertion}
  {a : Input} {ptr : Saved} {fn pos : String} {arg : Expr} {n : Nat} {v : Value}

theorem callObserved (ok : Valid g a) (h : Frame c g d (some ptr) q m)
    (ord : Object.Ordinary k) (room : m.blocks.size+n ≤ 2^31)
    (read : Observation p c d.site q b m arg v n)
    (invoke : ∀ out order stack, gather order stack = ([.ptr d.site.loc,v],[]) →
      Frame c g d (some ptr) q out → out.blocks.size = m.blocks.size+n →
      heap γ out ∗ c.loan γ d q b ∗ R ⊢
        wp p (.live (.invoke (value .void pos) fn order :: .drop :: k) stack out) w Φ) :
    heap γ m ∗ c.loan γ d q b ∗ R ⊢
      wp p (.live (.exec (modify g.vector fn pos arg) :: k) [] m) w Φ := by
  let i := value .void pos
  let self := mutable g.vector pos
  refine To.wp (t := .live (.eval (.call i fn [self,arg]) :: .drop :: k) [] m)
    (Segment.one rfl rfl) ?_
  have all : ∀ xs, xs.Perm [self,arg].zipIdx →
      heap γ m ∗ c.loan γ d q b ∗ R ⊢
        wp p (.live (callCode i fn xs ++ .drop :: k) [] m) w Φ := by
    intro xs perm
    have mem := mem_permutations_iff.mpr perm
    change xs ∈ [[(self,0),(arg,1)],[(arg,1),(self,0)]] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · apply (h.receiver (s := pos) ok (.eval arg :: .invoke i fn [0,1] :: .drop :: k) []).wp
      apply read (k := .invoke i fn [0,1] :: .drop :: k) (.refl m _) h.valid h.plan ord room
      intro out live _ step
      exact invoke _ [0,1] [v,.ptr d.site.loc] rfl (h.observed step live) step.size
    · apply read (k := .eval self :: .invoke i fn [1,0] :: .drop :: k) (.refl m _) h.valid h.plan ord room
      intro out live _ step
      have later := h.observed step live
      exact (later.receiver (s := pos) ok _ _).wp
        (invoke _ [1,0] [.ptr d.site.loc,v] rfl later step.size)
  apply wp_call_orders
  intro u step
  cases step with
  | call => exact all _ (.refl _)
  | callOrder _ order => exact all _ order.1

theorem aliasPush (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (pair : Pair a q)
    (ord : Object.Ordinary k) (safe : Safe k) (room : m.blocks.size ≤ 153)
    (next : ∀ u out word, Frame c g d (some ptr) u out → u.plan = q.plan →
      u.contents = [a.x,a.y,a.last] → u.size = 3 → u.cap = 4 → out.blocks.size ≤ 199 →
      heap γ out ∗ c.loan γ d u (unlimited (a.afterMove+2)) ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q (unlimited a.afterMove) ∗ R ⊢
      wp p (.live (.exec (modify g.vector pushName (g.pos 31 3)
        (atIndex g.vector (g.pos 31 15) (g.pos 31 20) a.index)) :: k) [] m) w Φ := by
  obtain ⟨x,view,val⟩ := pair.last
  have fit : Fits a.index := by unfold Fits Input.index; cases a.useRight <;> decide
  have budget : (unlimited a.afterMove).Legal := by
    have := ok.prefixSize
    simp only [unlimited,Budget.Legal,Input.afterMove,Input.afterCopy,Fits]; omega
  apply callObserved ok h ord (n := 2) (by omega)
    (Observation.atIndex spec (h.names ok).1 view fit)
  intro mid order stack gather valid size
  have rule := pushRule (γ := γ) spec valid (.inl ⟨_,view⟩) budget
    (pair.size.trans pair.capacity.symm) (by rw [pair.size]; decide) ord safe (by rw [pair.size]; omega)
  apply rule _ order stack gather w Φ R
  apply pushResult valid
  intro u out after same amount values capacity count
  rw [pair.contents,val] at values
  rw [Push.next,pair.size] at capacity
  have limit : a.afterMove + q.items.length ≤ 2147483647 := by
    have := ok.prefixSize
    change a.afterMove + q.size ≤ 2147483647
    rw [pair.size]; unfold Input.afterMove Input.afterCopy; omega
  rw [destruction_bill _ _ limit]
  change heap γ out ∗ c.loan γ d u (unlimited (a.afterMove+q.size)) ∗ R ⊢ _
  rw [pair.size] at amount count ⊢
  exact next _ _ _ after same values amount capacity (by omega)

def Input.funded (a : Input) := unlimited (a.afterMove+2+3)

theorem Input.legal (ok : Valid g a) : a.funded.Legal := by
  have := ok.prefixSize
  simp only [Input.funded,unlimited,Budget.Legal,Input.afterMove,Input.afterCopy,Fits]
  omega

theorem successfulMove (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (size : q.size = 3) (cap : q.cap = 4)
    (ord : Object.Ordinary k) (safe : Safe k) (room : m.blocks.size ≤ 199)
    (next : ∀ u out word, Frame c g d (some ptr) u out → u.plan = q.plan →
      u.contents = q.contents → u.size = 3 → u.cap = a.capacity → out.blocks.size ≤ 242 →
      heap γ out ∗ c.loan γ d u a.funded ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q (unlimited (a.afterMove+2)) ∗ R ⊢
      wp p (.live (.exec (modify g.vector reserveMoveName (g.pos 32 3)
        (lit (g.pos 32 18) a.capacity)) :: k) [] m) w Φ := by
  have big := ok.success
  have fit : Fits a.capacity := by unfold Fits; unfold limit at big; omega
  have enough : (unlimited (a.afterMove+2)).Legal := by
    have := ok.prefixSize
    simp only [unlimited,Budget.Legal,Input.afterMove,Input.afterCopy,Fits]; omega
  have rule := spec.move (γ := γ) (k := .drop :: k) (vs := []) h.valid h.plan enough h.null
    fit ord safe (by omega)
  have paid : Relocate.Enough (unlimited (a.afterMove+2)) q.size :=
    .inl (by change (-1 : Int) < 0; decide)
  rw [Relocate.post,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by change (-1 : Int) ≠ 0; decide),ite_eq_left paid,Int.toNat_natCast] at rule
  let pos := g.pos 32 3
  let arg := lit (g.pos 32 18) a.capacity
  refine To.wp (t := .live (.eval (.call (value .void pos) reserveMoveName [mutable g.vector pos,arg])
    :: .drop :: k) [] m) (Segment.one rfl rfl) ?_
  apply rule.unary (h.receiver ok) (literal fit) w Φ R
  intro e out word
  unfold Relocate.completed
  iintro ⟨W,⟨⟨%u,%facts,V⟩⟩,F⟩
  obtain ⟨rfl,rfl,_,amount,values,capacity,effect,live,plan⟩ := facts
  have latest := h.grown effect live plan
  have result := effect.effect.size
  have bill : counted (Relocate.pay (unlimited (a.afterMove+2)) (q.size+1)) q.items = a.funded := by
    change counted (unlimited (a.afterMove+2)) q.items = _
    rw [destruction_bill]
    · change unlimited (a.afterMove+2+q.size) = _
      rw [size]; rfl
    · change a.afterMove+2+q.size ≤ 2147483647
      have := ok.prefixSize; unfold Input.afterMove Input.afterCopy; omega
  have drop : To p (.live (.drop :: k) [.unit] out) (.live k [] out) := Segment.one rfl rfl
  have tail := next u out (w ++ (releases q.items ++ [(Relocate.tempSite m).entry])) latest
    effect.shared values (amount.trans size) capacity (by omega)
  unfold Views.loan at tail
  simp only [resume,bill]
  iapply drop.wp tail $$ [$W $V $F]

theorem reuseRule (spec : Spec p c) (ok : Valid g a)
    (h : Frame c g d (some ptr) q m) (pair : Pair a q)
    (ord : Object.Ordinary k) (safe : Safe k) (room : m.blocks.size ≤ 153)
    (next : ∀ u out word, Frame c g d (some ptr) u out → u.plan = q.plan →
      u.contents = [a.x,a.y,a.last] → u.size = 3 → u.cap = a.capacity → out.blocks.size ≤ 242 →
      heap γ out ∗ c.loan γ d u a.funded ∗ R ⊢ wp p (.live k [] out) word Φ) :
    heap γ m ∗ c.loan γ d q (unlimited a.afterMove) ∗ R ⊢
      wp p (.live ((reuse g a).map Instr.exec ++ k) [] m) w Φ := by
  unfold reuse
  simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  refine aliasPush spec ok h pair ?_ ?_ room ?_
  · exact ord
  · exact safe
  intro u mid word pre shared values size cap frontier
  apply successfulMove spec ok pre size cap ord safe frontier
  intro v out word last same contents amount capacity bound
  exact next _ _ _ last (same.trans shared) (contents.trans values) amount capacity bound

end Theseus.Library.Mini.Caller
