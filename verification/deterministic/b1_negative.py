"""Generate a checked failure at a live invocation for each current linked getter."""

def proof(prefix, side, wide, edit):
    if side not in ("A", "B") or (wide and side != "B") or edit not in ("transitive-include", "broken-substitute"):
        raise ValueError("unsupported getter counterexample")
    a = side == "A"
    plus = a and edit == "transitive-include"
    actual = ("(.num 4)" if plus else "(.num 0)") if a else "(Unique.ptr none)"
    promised = "(.num 3)" if a else "(Unique.ptr (some 7))"
    stored = "(3 : Int)" if a else "(some (7,41) : Unique.Holding)"
    field = "value" if a else "ptr"
    cls = "Accumulator" if a else "OwnerCell"
    ty = ".int" if a else "(.ptr .int)"
    addr = '⟨"receiver",1,2,3⟩' if wide else '⟨"receiver",1,3⟩'
    tag = 'some (OneField.member 1 0 .int (.num 0))' if wide else 'none'
    extra = "by decide,by decide,rfl," if wide else ""
    held = "" if a else '''
def target : Block :=
  { storage := .dynamic false, ty := some .int, size := 1, fill := .uninit,
    cells := (∅ : Std.TreeMap Nat Value).insert 0 (.num 41) }
'''
    tail = "" if a else ",none,none,none,some target"
    target = "trivial" if a else "⟨target,⟨by decide,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩"
    payload = "Accumulator.Bound before" if a else """receiver.root ≠ 7 ∧ receiver.member ≠ 7 ∧
      (state l).load (.loc ⟨7,0⟩) = .ok (.num 41)"""
    index = "receiver.tag ≠ 7 ∧ (state l).load (.loc ⟨receiver.tag,0⟩) = .ok (.num 0) ∧\n      " if wide else ""
    last = "by unfold Accumulator.Bound before; decide" if a else (
        "by decide,rfl,by decide,by decide,rfl" if wide else "by decide,by decide,rfl")
    total, align, offset = (4,4,0) if a else (16,8,8) if wide else (8,8,0)
    slots = "[(0,4),(8,8)]" if wide else f"[(0,{total})]"
    # The generator shares the exact receiver model and pointer agreement with the valid substitution.
    body = prefix + f'''
def memberAt : Expr → Option String
  | .cast _ "LValueToRValue" (.member _ _ fld) => some fld
  | _ => none

def receiver : Site := {addr}
def before := {stored}
def promised : Value := {promised}
def actual : Value := {actual}
{held}
def state (l : Names) : Memory :=
  {{ blocks := #[none,some (receiver.header l),{tag},some (image receiver promised){tail}]
    scopes := [{{ names := [(receiver.id,receiver.loc)], owned := [receiver.root] }}] }}

theorem live (l : Names) : Supports l receiver before (state l) :=
  ⟨by decide,by decide,rfl,{extra}⟨promised,rfl⟩,{target}⟩

theorem ready (l : Names) : Ready l receiver before (state l) :=
  ⟨⟨by decide,rfl,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rfl⟩,
    ⟨by decide,rfl,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rfl⟩⟩

theorem inputs (l : Names) :
    (state l).blocks.size + 2 ≤ 2^31 ∧ (state l).load (.loc receiver.field) = .ok promised ∧
    {index}{payload} :=
  ⟨by change {6 if a else 10} ≤ 2^31; decide,rfl,{last}⟩

theorem issued (l : Names) (γ : GName) :
    heap γ {{}} ⊢ |==> (heap γ (state l) ∗ tickets γ (assets receiver before)) :=
  issue_checked (xs := assets receiver before) (by decide) rfl

theorem wrongTicket (l : Names) :
    (checkEntry (state l) (cellKey receiver.field) (.cell 0 {ty} .live actual)).isSome = false := rfl

def Wrong (p : Program) (key : String) (l : Names) : Prop :=
  ∀ {{s : Site}} {{m : Memory}}, Supports l s before m → Ready l s before m →
    Method.Observation p m s.loc key .none actual ∧ actual ≠ promised

theorem specific {{p : Program}} {{key : String}} (bad : Wrong p key l) (i : Info) (vs : Stack) :
    To p (.live [.invoke i key [0]] (.ptr receiver.loc :: vs) (state l))
      (.live [] (actual :: vs) (Method.padded (state l) 1)) ∧ actual ≠ promised := by
  obtain ⟨called,ne⟩ := bad (live l) (ready l)
  exact ⟨called i [0] _ vs [] rfl (fun _ _ => rfl)
    (by change (state l).blocks.size + 1 ≤ 2^31; have := (inputs l).1; omega), ne⟩

theorem twice {{p : Program}} {{key : String}} (bad : Wrong p key l) (s : Site) :
    Maintenance.Twice p key s.loc actual (fun γ => tickets γ (assets s before)) (Supports l s before) := by
  apply Maintenance.twice
  intro m ok γ i k vs
  have observe : Open p key m s.loc actual (fun γ => tickets γ (assets s before)) (Supports l s before) :=
    lift (valid := Ready l s before m) (fun γ => read (γ := γ) ok) (fun r => (bad ok r).1)
      (fun r => r.direct.runtime) (preserve ok)
  exact observe γ i [0] _ vs k rfl

#print axioms inputs
#print axioms issued
#print axioms live
#print axioms ready
#print axioms wrongTicket
#print axioms specific
#print axioms twice
'''
    for u in (side, "AB", "BA"):
        p = 'Pair.inv'+u
        d = 'getter' if u==side else 'frontGetter' if u[0]==side else 'backGetter'
        tag_def = f'def tag := cpp_select% (field {p}_declarations "{cls}" "tag")\n' if wide else ""
        first = "tag.field," if wide else ""
        id0 = "tag.field.id," if wide else ""
        body += f'''
namespace At{u}
{tag_def}def dataField := cpp_select% (field {p}_declarations "{cls}" "{field}")
def names : Names := ⟨{id0}dataField.field.id⟩
def expr := DiagnosticSite.atExpr {d} [0,0,0]

theorem layout :
    {p}.records.filter (·.name == "{cls}") = [dataField.layout.record] ∧
    dataField.layout.record.fields = [{first}dataField.field] ∧
    dataField.slot = {int(wide)} ∧
    Memory.layout {p}.records ({p}.records.length+1) dataField.layout.record.fields =
      .ok ⟨{total},{align},{slots}⟩ ∧
    {p}.funcs.filter (·.name == {d}.key) = [{d}.fn] ∧
    (state names).member (.loc receiver.loc) dataField.field.id = .ok (.loc receiver.field) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refuse : ¬ Selected {side.lower()} {d} dataField := by
  intro chosen
  have bad : (returned {d}.fn).map (fun e => e.info.atLoc) ≠
      (returned {side.lower()}.fn).map (fun e => e.info.atLoc) ∨
      (returned {d}.fn).bind memberAt ≠ (returned {side.lower()}.fn).bind memberAt := by decide
  rw [chosen.fn] at bad
  exact bad.elim (fun h => h rfl) (fun h => h rfl)

theorem bad : Wrong {p} {d}.key names := by
  intro s m {"ok" if u == side and not wide else "_"} r
'''
        if u == side and a:
            body += '''  let t : Accumulator.Site := ⟨s.id,s.root,s.member⟩
  have block : t.storage m = image s promised := by
    have hit : m.blocks[s.member]? = some (some (image s promised)) := r.slot.present
    simp [Accumulator.Site.storage,t,hit]
  have source : Accumulator.Ready m t 3 := by
    refine ⟨⟨r.direct,ok.before,?_⟩,?_⟩
    · refine ⟨(∅ : Std.TreeMap Nat Value).insert 0 promised,?_⟩
      exact r.slot.present
    rw [block]
    exact r.slot
  exact Version.different source
'''
        elif u == side and not wide:
            body += '''  let t : Unique.Site := ⟨s.id,s.root,s.member⟩
  have source : OwnerDestroy.Ready m t (some 7) :=
    ⟨ok.nz,ok.before,ok.header,r.slot,ok.target⟩
  exact Version.different source
'''
        else:
            if u == side or plus:
                body += f'''  have access : (Method.body "{cls}" s.loc .none m).member (.loc s.loc) names.member = .ok (.loc s.field) :=
    r.direct.inside.member (f := ⟨names.member,false,some s.field,{offset}⟩) rfl rfl
'''
            if u == side:
                body += "  exact Version.different r.direct rfl access r.slot\n"
            else:
                body += f'''  refine ⟨Method.observe (result := {ty}) (e := expr) r.direct (.inl rfl) trivial rfl rfl ?_, ?_⟩
'''
                if plus:
                    body += '''  · have fits : Fits ((3 : Int)+1) := by unfold Fits; decide
    refine Eval.add rfl (fun _ _ => rfl) ?_ Eval.lit fits
    exact eval_read (Eval.member (r.direct.self trivial) access) (Method.slot r.slot) (by simp)
'''
                else:
                    body += "  · exact " + ("Eval.lit" if a else "Eval.cast Eval.lit (by decide) rfl") + "\n"
                body += "  · intro h; cases h\n"
        body += f'''
theorem disagreement (i : Info) (vs : Stack) :
    To {p} (.live [.invoke i {d}.key [0]] (.ptr receiver.loc :: vs) (state names))
      (.live [] ({actual} :: vs) (Method.padded (state names) 1)) ∧ ({actual} : Value) ≠ {promised} :=
  specific bad i vs

theorem changedClient :
    Maintenance.Twice {p} {d}.key receiver.loc {actual}
      (fun γ => tickets γ (assets receiver before)) (Supports names receiver before) :=
  twice bad receiver

#print axioms layout
#print axioms refuse
#print axioms bad
#print axioms disagreement
#print axioms changedClient
end At{u}
'''
    return body + "\nend\nend Ordered\nend Version\n"
