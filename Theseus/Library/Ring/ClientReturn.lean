import Theseus.Library.Ring.ClientLocals

/-! Main returns the value of an automatic scalar. The returned
integer remains on the stack while the younger objects retire and
the ring destructor returns the backing slice. -/
namespace Theseus.Library.Ring.Client
open Logic Logic.Indexed

def localReturn (pos id : String) :=
  Stmt.ret (some (.cast ⟨.int,.prvalue,pos⟩ "LValueToRValue" (var pos id .int)))

def preceding (ids : List Nat) :=
  ids.map (fun j => ("",Value.loc ⟨j,0⟩)) ++ [("",Value.loc ⟨2,0⟩)]

def destroyAll (ids : List Nat) : Code :=
  ids.map (fun j => Instr.destroy "" (.loc ⟨j,0⟩)) ++ destroyCode

variable {p : Program} {A : Attachment} {n j : Nat} {m : Memory} {ids : List Nat}
  {names : List (String × Addr)} {id : String} {x : Int}

theorem localActions (listing : m.scopes =
    [{names,owned := ids ++ [2,1],exits := [("",.loc ⟨2,0⟩)]},{}])
    (held : A.held (fresh n) m) (all : ∀ j ∈ ids, Scalar j m) :
    m.actions = preceding ids := by
  obtain ⟨root,present,phase⟩ := A.active held
  change m.blocks[2]? = some (some root) at present
  let active := fun (j : Nat) => m.blocks[j]?.join.any fun b =>
    b.phase != .ended || b.owedAt.isSome
  have rootActive : active 2 = true := by simp [active,present,phase]; exact .inl rfl
  have filtered : ids.filter active = ids := by
    apply List.filter_eq_self.mpr
    intro i h
    obtain ⟨b,hb,good,_⟩ := (all i h).active
    simp [active,hb,good.2.2.1]; exact .inl rfl
  have exits : m.actions = Memory.interleaveExits (ids ++ (2 :: [1].filter active))
      [("",.loc ⟨2,0⟩)] := by
    simp only [Memory.actions,listing,List.filter_append]
    change Memory.interleaveExits (ids.filter active ++ List.filter active [2,1])
      (List.filter (fun _ => active 2) [("",.loc ⟨2,0⟩)]) = _
    simp only [List.filter_cons,List.filter_nil,filtered,rootActive,↓reduceIte]
  rw [exits]
  clear listing filtered exits
  induction ids with
  | nil =>
    simp [Memory.interleaveExits,preceding]
    intro impossible
    cases impossible
  | cons i ids ih =>
    have ne : 2 ≠ i := Nat.ne_of_lt (Nat.lt_trans (by decide) (all i (by simp)).away)
    have eq : (Value.loc ⟨2,0⟩ == Value.loc ⟨i,0⟩) = false := by
      change (2 == i && (0 : Nat) == 0) = false
      simp [beq_eq_false_iff_ne.mpr ne]
    simp only [List.cons_append,Memory.interleaveExits,eq,Bool.false_eq_true,↓reduceIte]
    exact congrArg (("",Value.loc ⟨i,0⟩) :: ·)
      (ih (fun j h => all j (List.mem_cons_of_mem _ h)))

theorem localLeave (actions : m.actions = preceding ids) (x : Int) :
    To p (.live returning [.num x] m) (.live (destroyAll ids) [.num x] m) := by
  refine To.step (u := .live [.leave,.jump .ret,.endCall "main" .int] [.num x] m)
    rfl rfl (Segment.one ?_ rfl)
  change [State.live (cleanupCode m ++ [.jump .ret,.endCall "main" .int]) [.num x] m] = _
  simp only [cleanupCode,actions,preceding,List.map_append,List.map_map,List.append_assoc]
  rfl

theorem returnValue {b : Block} (name : m.lookup id = .ok (.loc ⟨j,0⟩))
    (slot : Slot m ⟨j,0⟩ b 0 .int .live (.num x)) (pos : String) :
    To p (.live (rest [localReturn pos id]) [] m) (.live returning [.num x] m) :=
  Arguments.ret (eval_read (Eval.var name) slot (by intro eq; cases eq))

end Theseus.Library.Ring.Client
