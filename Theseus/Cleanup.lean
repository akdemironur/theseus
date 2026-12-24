import Theseus.Control
import Theseus.Sequencing

/-! Lifetime extension, rollback order and destruction of completed members. -/

namespace Theseus.Memory

/-- The complete object stays in the current initializer's cleanup list.
    An exception before the binding succeeds still leaves the cleanup
    obligations in their original scope. -/
inductive Mark (m : Memory) (obj : Value) : Checked Memory → Prop where
  | error : m.extensionTarget obj = .error f → Mark m obj (.error f)
  | remember {inner outer : Scope} : m.extensionTarget obj = .ok (rootId, inner, outer, rest) →
      Mark m obj (.ok {m with scopes :=
        {inner with extended := rootId :: inner.extended} :: outer :: rest})

/-- [class.temporary]/6–7. Transfer only the result root and selected
    materializations. Both subsequences retain their cleanup order. -/
inductive Promotion (m : Memory) (obj : Value) : Checked Memory → Prop where
  | error : m.extensionTarget obj = .error f → Promotion m obj (.error f)
  | move {inner outer : Scope} :
      m.extensionTarget obj = .ok (rootId, inner, outer, rest) →
      Separated (movesWith inner rootId) inner.owned owners others →
      Separated (cleanupMoves inner rootId) inner.exits moves stays →
      Promotion m obj (.ok {m with scopes :=
        {inner with owned := others, exits := stays, extended := []} ::
        {outer with owned := owners ++ outer.owned, exits := moves ++ outer.exits} :: rest})

/-- A reference owns no result object. The two partitions depend only on
    completed materializations, including when none were selected. -/
inductive MarkedPromotion (m : Memory) : Checked Memory → Prop where
  | missing : m.scopes = [] → MarkedPromotion m (.error (.unsupported "no enclosing scope"))
  | single : m.scopes = [s] → MarkedPromotion m (.error (.unsupported "no enclosing scope"))
  | move {inner outer : Scope} : m.scopes = inner :: outer :: rest →
      Separated inner.extended.contains inner.owned owners others →
      Separated (selectedCleanup inner.extended.contains) inner.exits moves stays →
      MarkedPromotion m (.ok {m with scopes :=
        {inner with owned := others, exits := stays, extended := []} ::
        {outer with owned := owners ++ outer.owned, exits := moves ++ outer.exits} :: rest})

end Theseus.Memory

namespace Theseus

/-- Both lifetime operations leave the glvalue on the stack for binding. -/
inductive Extension (i : Info) (k : Code) (action : Value → Checked Memory → Prop) :
    Stack → State → Prop where
  | empty : Extension i k action [] (checked i (.error (.unsupported "empty operand stack")))
  | fault : action obj (.error f) → Extension i k action (obj :: vs) (checked i (.error f))
  | success : action obj (.ok m') → Extension i k action (obj :: vs) (.live k (obj :: vs) m')

/-- [dcl.init.ref]. The reference binds after evaluation and before
    full-expression cleanup. There need not be a materialization. -/
inductive ReferencePlan (x : Param) (k : Code) (vs : Stack) (m : Memory) : Expr → State → Prop where
  | simple : (∀ i a, e ≠ .cleanup i a) →
      ReferencePlan x k vs m e (.live (.eval e :: .bind e.info x :: k) vs m)
  | scope : ReferencePlan x k vs m (.cleanup i a)
      (.live (.eval a :: .commitReference i :: .bindOuter i x :: .leave :: k) vs m.enter)

/-- [class.temporary]/6–7, [except.ctor]/2–3. The array owns the
    completed prefix. The two independent lists track storage retirement
    and destructor calls. The root is absent for new[] and class fields. -/
inductive Rollback : Option Nat → Memory → Memory → Prop where
  | unchanged : Rollback none m m
  | empty : Rollback (some rootId) ⟨bs, []⟩ ⟨bs, []⟩
  | ordered {s : Scope} :
      GuardOrder (· == rootId) s.extended.contains s.owned owners →
      GuardOrder (Memory.selectedCleanup (· == rootId))
        (Memory.selectedCleanup s.extended.contains) s.exits actions →
      Rollback (some rootId) ⟨bs, s :: rest⟩
        ⟨bs, {s with owned := owners, exits := actions} :: rest⟩

/-- No change in cleanup order is permitted before a successful
    attachment. A failure to attach propagates the primitive fault. -/
inductive ElementAttachment (i : Info) (arr : Value) (k : Code) (m : Memory) :
    Stack → State → Prop where
  | empty : ElementAttachment i arr k m []
      (checked i (.error (.unsupported "empty operand stack")))
  | error : m.recordElement arr v = .error f →
      ElementAttachment i arr k m (v :: vs) (checked i (.error f))
  | attach {mid : Memory} : m.recordElement arr v = .ok mid →
      Rollback (mid.rollbackTarget arr) mid out →
      ElementAttachment i arr k m (v :: vs) (.live k vs out)

/-- A completed member has a transferred destructor. A started scalar
    needs an end action as well. A reference never owns its referent. -/
inductive PendingMember (m : Memory) (f : Member) : String → Addr → Prop where
  | registered : f.isRef = false → f.binding = some a →
      m.blocks[a.block]? = some (some b) → b.destructor = some d → PendingMember m f d a
  | ordinary : f.isRef = false → f.binding = some a →
      m.blocks[a.block]? = some (some b) → b.destructor = none →
      b.phase ≠ .reserved → b.phase ≠ .ended → PendingMember m f "" a

/-- Read declarations from first to last, pushing each pending action
    onto the continuation. Execution therefore starts at the last
    completed field, including for an incomplete outer constructor. -/
inductive MemberCleanup (m : Memory) : List Member → Code → Code → Prop where
  | nil : MemberCleanup m [] k k
  | skip : (∀ d a, ¬PendingMember m f d a) →
      MemberCleanup m fs k code → MemberCleanup m (f :: fs) k code
  | push : PendingMember m f d a →
      MemberCleanup m fs (.destroy d (.loc a) :: k) code → MemberCleanup m (f :: fs) k code

end Theseus
