import Theseus.Framework.ScalarCall
import Theseus.Framework.MutableVC
import Theseus.Framework.ScalarWitness
import Theseus.Logic.SegmentSound

/-! A mutable view with finite all-orders execution. Track the original
allocation as well as the current values, so an offset view cannot silently
overwrite either neighbour. The ordinary Read and Frame rules do the
machine-level work. No ownership assertion occurs in the public claim. -/
namespace Theseus.Framework.Buffer.Direct
open Logic Logic.Indexed Mutable

/-- Raw entries outside the view remain identical, including absent entries. -/
def Outside (m store : Memory) (a : Addr) (len : Nat) : Prop :=
  ∀ b, m.blocks[a.block]? = some (some b) →
    ∃ cells, store.blocks[a.block]? = some (some {b with cells}) ∧
      ∀ j, j < a.index ∨ a.index + len ≤ j → cells[j]? = b.cells[j]?

structure Contents (c : Input) (store : Memory) (ys : List Int) : Prop where
  values : Values c store ys
  length : ys.length = c.length
  outside : Outside c.caller store c.base c.length

def Runs (p : Program) (c : Input) (env : Env) (used : Nat) (ys : List Int)
    (ss : List Stmt) (Q : PostState) : Prop :=
  ∀ store cur k vs, Frame c.caller store cur c.base used env → Contents c store ys →
    ∃ store' out ρ t zs, Q ρ t zs ∧ Frame c.caller store' out c.base t ρ ∧
      Contents c store' zs ∧ To p (.live (ss.map Instr.exec ++ k) vs cur) (.live k vs out)

variable {p : Program} {c : Input} {env : Env} {ys : List Int} {e l r : Expr}
  {i h : Info} {x y z : Int} {n j : Nat} {v : Value} {id : String} {d : Binding}
  {store cur : Memory} {op : String} {Q : PostState} {ss body : List Stmt} {ds : List Binding}

theorem Contents.write (h : Contents c store ys) {b : Block}
    (slot : Slot store (advance c.base j) b c.gen .int .live (.num x))
    (idx : ys[j]? = some x) (y : Int) :
    Contents c (put store (advance c.base j) b (.num y)) (ys.set j y) := by
  have lt := (List.getElem?_eq_some_iff.mp idx).choose
  refine ⟨?_, by rw [List.length_set, h.length], ?_⟩
  · intro k w get
    by_cases eq : j = k
    · subst k
      rw [List.getElem?_set_self lt] at get
      cases get
      exact ⟨_,slot.after trivial⟩
    rw [List.getElem?_set_ne eq] at get
    obtain ⟨_,other⟩ := h.values _ _ get
    exact slot.frame other (by simp [advance, eq]) _
  · intro old found
    obtain ⟨cells,present,same⟩ := h.outside old found
    cases Option.some.inj (Option.some.inj (present.symm.trans slot.present))
    have bound := (Array.getElem?_eq_some_iff.mp present).choose
    refine ⟨cells.insert (c.base.index+j) (.num y), by simp [put, advance, bound], ?_⟩
    intro k off
    rw [h.length] at lt
    have ne : c.base.index + j ≠ k := by omega
    simp [Std.TreeMap.getElem?_insert, ne, same k off]

theorem Runs.done (post : Q env n ys) : Runs p c env n ys [] Q :=
  fun _ _ _ _ f h => ⟨_,_,_,_,_,post,f,h,.refl⟩

theorem Runs.skip (rest : Runs p c env n ys ss Q) : Runs p c env n ys (.skip::ss) Q := by
  intro store cur k vs f h
  obtain ⟨_,_,_,_,_,q,g,v,t⟩ := rest store cur k vs f h
  exact ⟨_,_,_,_,_,q,g,v,(Exec.skip _ _).trans t⟩

theorem Runs.sequence (rest : Runs p c env n ys (body ++ ss) Q) :
    Runs p c env n ys (.seq body :: ss) Q := by
  intro store cur k vs f h
  obtain ⟨_,_,_,_,_,q,g,v,t⟩ := rest store cur k vs f h
  simp only [List.map_append,List.append_assoc] at t
  exact ⟨_,_,_,_,_,q,g,v,Arguments.seq.trans t⟩

theorem Runs.block (run : Runs p c ([]::env) n ys body (fun env' n' ys' =>
    ∃ ds tail, env' = ds::tail ∧ Runs p c tail n' ys' ss Q)) :
    Runs p c env n ys (.block body :: ss) Q := by
  intro store cur k vs f h
  obtain ⟨_,mid,_,_,_,⟨_,_,rfl,rest⟩,g,val,t⟩ :=
    run _ _ (.leave :: (ss.map Instr.exec ++ k)) vs f.enter h
  obtain ⟨_,_,_,_,_,q,g',v,t'⟩ := rest _ mid.leave k vs g.leave val
  exact ⟨_,_,_,_,_,q,g',v,Arguments.block.trans (t.trans ((To.leave g.noDtor).trans t'))⟩

theorem Runs.close (rest : Runs p c env n ys ss Q) :
    Runs p c (ds::env) n ys [] (fun ρ n' ys' =>
      ∃ ds tail, ρ = ds::tail ∧ Runs p c tail n' ys' ss Q) :=
  Runs.done ⟨_,_,rfl,rest⟩

theorem Runs.prepend {s : Stmt} {ρ : Env} {t : Nat}
    (step : ∀ store cur, Frame c.caller store cur c.base n env → Values c store ys →
      ∃ out, Exec p s cur out ∧ Frame c.caller store out c.base t ρ)
    (rest : Runs p c ρ t ys ss Q) : Runs p c env n ys (s :: ss) Q := by
  intro store cur k vs f h
  obtain ⟨_,path,g⟩ := step store cur f h.values
  obtain ⟨_,_,_,_,_,q,g',v,t'⟩ := rest _ _ k vs g h
  exact ⟨_,_,_,_,_,q,g',v,(path _ _).trans t'⟩

theorem Runs.localInt (room : c.caller.blocks.size + n < 2^31)
    (plain : (match e with | .cleanup .. => false | _ => true) = true)
    (read : Read p c ((⟨id,n,.int,none,false⟩::ds)::env) ys e (.num x))
    (rest : Runs p c ((⟨id,n,.int,some (.num x),false⟩::ds)::env) (n+1) ys ss Q) :
    Runs p c (ds::env) n ys (.decl ⟨id,.int,false⟩ e :: ss) Q :=
  prepend (fun _ _ f vals => f.initialize room plain (read _ _ _ (f.declare id none) vals)) rest

theorem Runs.increase (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x+1))
    (rest : Runs p c (assign env d.pos (.num (x+1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "++" false (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.increase hit ty old result room) rest

theorem Runs.decrease (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x)) (result : i.ty = .int)
    (room : Fits (x-1))
    (rest : Runs p c (assign env d.pos (.num (x-1))) n ys ss Q) :
    Runs p c env n ys (.eval (.unary i "--" false (.var h id)) :: ss) Q :=
  prepend (fun _ _ f _ => f.modify hit ty old fun loc slot =>
    Exec.discard (Eval.dec (post := false) loc result slot.modifiable
      (slot.load (by intro h; cases h)) room (slot.write _))) rest

theorem Runs.localWrite (hit : resolve env id = some d)
    (ty : d.ty = .int) (old : d.val = some (.num x))
    (rhs : Read p c env ys e (.num y))
    (rest : Runs p c (assign env d.pos (.num y)) n ys ss Q) :
    Runs p c env n ys (.eval (.binary i "=" (.var h id) e) :: ss) Q :=
  prepend (fun _ _ f vals => f.modify hit ty old fun loc slot =>
    Exec.discard (eval_assign (rhs _ _ _ f vals) loc slot)) rest

theorem Runs.write (rhs : Read p c env ys e (.num y))
    (ptr : Read p c env ys l (.ptr c.base)) (idx : Read p c env ys r (.num z))
    (nonnegative : z = ↑j) (index : ys[j]? = some x)
    (rest : Runs p c env n (ys.set j y) ss Q) :
    Runs p c env n ys (.eval (.binary i "=" (.binary h "[]" l r) e)::ss) Q := by
  intro store cur k vs f vals
  subst z
  obtain ⟨b,visible,actual,scalar⟩ := vals.values.atIndex f index
  have lhs := eval_subscript (info := h) (ptr _ _ _ f vals.values) (idx _ _ _ f vals.values) actual scalar
  obtain ⟨_,_,_,_,_,q,g,v,t⟩ := rest _ _ k vs (f.write actual.present j y) (vals.write visible index y)
  exact ⟨_,_,_,_,_,q,g,v,(Exec.discard (eval_assign (rhs _ _ _ f vals.values) lhs actual) _ _).trans t⟩

theorem Runs.branch {test : Expr} {yes no : Stmt} (path : Prop) [Decidable path]
    (guard : Read p c env ys test (boolean (decide path)))
    (positive : path → Runs p c env n ys (yes::ss) Q)
    (negative : ¬path → Runs p c env n ys (no::ss) Q) :
    Runs p c env n ys (.branch test yes no :: ss) Q := by
  intro store cur k vs f h
  have chosen : Runs p c env n ys ((if path then yes else no)::ss) Q := by
    split
    · exact positive (by assumption)
    · exact negative (by assumption)
  obtain ⟨_,_,_,_,_,q,g,v,t⟩ := chosen _ _ k vs f h
  exact ⟨_,_,_,_,_,q,g,v,(branchTo (guard _ _ _ f h.values)).trans t⟩

theorem Runs.loop {α : Type} {test : Expr} {step : Stmt} (ann : Loop α) (start : α)
    (initial : ann.valid start)
    (locals : env = fill (ann.locals start) env)
    (cost : n = ann.slots start) (content : ys = ann.data start)
    (guard : ∀ s, ann.valid s → Read p c (fill (ann.locals s) env) (ann.data s)
      test (boolean (decide (0 < ann.rank s))))
    (body : ∀ s, ann.valid s → 0 < ann.rank s →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) [step]
        (fun ρ' n' ys' => ∃ t, ann.valid t ∧ ann.rank t < ann.rank s ∧
          ρ' = fill (ann.locals t) env ∧ n' = ann.slots t ∧ ys' = ann.data t))
    (exit : ∀ s, ann.valid s → ann.rank s = 0 →
      Runs p c (fill (ann.locals s) env) (ann.slots s) (ann.data s) ss Q) :
    Runs p c env n ys (.loop test step .skip true :: ss) Q := by
  intro store cur k vs f h
  let tail := ss.map Instr.exec ++ k
  have go (r : Nat) (s : α) (store cur : Memory) (rank : ann.rank s = r) (valid : ann.valid s)
      (frame : Frame c.caller store cur c.base (ann.slots s) (fill (ann.locals s) env))
      (vals : Contents c store (ann.data s)) :
      ∃ store' out ρ t zs, Q ρ t zs ∧ Frame c.caller store' out c.base t ρ ∧
        Contents c store' zs ∧ To p (.live (loopTest test step .skip ++ tail) vs cur) (.live k vs out) := by
    induction r using Nat.strongRecOn generalizing s store cur with
    | ind r ih =>
      have check := guard s valid _ _ _ frame vals.values
      rw [rank] at check
      cases r with
      | zero =>
        obtain ⟨_,_,_,_,_,q,g,v,path⟩ := exit s valid rank store cur k vs frame vals
        refine ⟨_,_,_,_,_,q,g,v,(check _ _).trans ?_⟩
        exact (To.choose (b := false) rfl).trans path
      | succ r =>
        obtain ⟨_,mid,_,_,_,⟨u,v,lt,rfl,rfl,rfl⟩,g,t,path⟩ :=
          body s valid (by omega) store cur (.again test step .skip :: tail) vs frame vals
        obtain ⟨_,_,_,_,_,q,g',v',rest⟩ := ih _ (by omega : ann.rank u < r+1) u _ mid rfl v g t
        refine ⟨_,_,_,_,_,q,g',v',(check _ _).trans ?_⟩
        refine (To.choose (b := true) rfl).trans (path.trans ?_)
        refine To.step (u := .live (.exec .skip :: (loopTest test step .skip ++ tail)) vs mid)
          rfl rfl ?_
        exact (Exec.skip _ _).trans rest
  rw [locals,cost] at f
  rw [content] at h
  obtain ⟨_,_,_,_,_,q,g,v,path⟩ := go _ start store cur rfl initial f h
  exact ⟨_,_,_,_,_,q,g,v,To.step rfl rfl path⟩

def Returns (cost : Nat) (post : List Int → Prop) : PostState :=
  fun ρ t ys => ∃ ds, ρ = [ds] ∧ t = cost ∧ post ys

macro "direct_loop " ann:term:arg start:term:arg : tactic =>
  `(tactic| (apply Runs.loop $ann $start; all_goals try rfl))

macro "direct_command" : tactic =>
  `(tactic| first
    | apply Runs.close
    | apply Runs.done
    | apply Runs.block
    | apply Runs.sequence
    | apply Runs.skip
    | (apply Runs.localInt; case plain => rfl)
    | (apply Runs.decrease
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | (apply Runs.increase
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl
       case result => rfl)
    | apply Runs.write
    | (apply Runs.localWrite
       case hit => cpp_range_hit
       case ty => rfl
       case old => rfl))

macro "direct_sweep" : tactic =>
  `(tactic| repeat' first
    | direct_command
    | cpp_range_read_step
    | (apply cell_eq; try simp only [List.length_set])
    | cpp_range_pure)

end Theseus.Framework.Buffer.Direct
