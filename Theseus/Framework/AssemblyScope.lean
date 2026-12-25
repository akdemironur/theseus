import Theseus.Syntax

/-! Lexical closure for the package assembly fragment. The importer gives
    each declaration a distinct id even when C++ spellings coincide. A
    repeated use of that id, including a field initializer, is a reference.
    This check supplies no execution or object-lifetime evidence. -/
namespace Theseus.Framework.Assembly

namespace Scope

mutual
  def locals : Stmt → List String
    | .seq ss | .block ss => localList ss
    | .decl x _ | .arrayDecl x _ | .constDecl x _ | .uninit _ x => [x.id]
    | .branch _ a b | .loop _ a b _ => locals a ++ locals b
    | .arrayFor x _ b => x.id :: locals b
    | .unionDecl _ x fs _ => x.id :: fs.map Param.id
    | .attempt b hs => locals b ++ catchList hs
    | _ => []

  def localList : List Stmt → List String
    | [] => []
    | s :: ss => locals s ++ localList ss

  def catchList : List (Option Param × Stmt) → List String
    | [] => []
    | h :: hs => catchIds h ++ catchList hs

  def catchIds : Option Param × Stmt → List String
    | (x,s) => x.toList.map Param.id ++ locals s
end

private def params : List Param → List Param
  | ⟨"this",.ptr (.record _),false⟩ :: xs => xs
  | xs => xs

private def validType (p : Program) : Ty → Bool
  | .ptr t | .array t _ => validType p t
  | .record owner => p.records.any (·.name == owner)
  | _ => true

def fields (p : Program) : Ty → List Param
  | .record owner => ((p.records.find? (·.name == owner)).map Record.fields).getD []
  | _ => []

private def bound (xs : List Param) (id : String) (ty : Ty) : Bool :=
  xs.any fun x => x.id == id && x.ty == ty

private def arguments (xs : List Param) (args : List Expr) : Bool :=
  xs.map Param.ty == args.map (·.info.ty)

/-- Constructors and destructors have one extra implicit receiver. -/
def special (p : Program) (key owner : String) (args : List Expr) : Bool :=
  match p.funcs.find? (·.name == key) with
  | some {params := ⟨"this",.ptr (.record name),false⟩ :: ps, result := .void, ..} =>
    name == owner && arguments ps args
  | _ => false

mutual
  def expression (p : Program) (env : List Param) (e : Expr) : Bool :=
    validType p e.info.ty &&
    match e with
    | .lit .. => true
    | .var i id => bound env id i.ty
    | .cast _ kind a =>
      ["LValueToRValue","NoOp","ArrayToPointerDecay","NullToPointer"].contains kind &&
        expression p env a
    | .unary _ op _ a => ["*","&","++","--","!","-","+"].contains op && expression p env a
    | .binary _ op a b =>
      ["=","==","!=","+","-","*","<",">","<=",">=","||","&&"].contains op &&
        expression p env a && expression p env b
    | .deleteObj _ _ a => expression p env a
    | .member i base id => expression p env base && bound (fields p base.info.ty) id i.ty
    | .call i key args | .specialization i key args =>
      match p.funcs.find? (·.name == key) with
      | none => false
      | some fn => fn.result == i.ty && arguments fn.params args && expressions p env args
    | .construct ⟨.record owner,_,_⟩ key args =>
      special p key owner args && expressions p env args
    | .aggregate ⟨.record _,_,_⟩ _ args | .initList _ args => expressions p env args
    | _ => false

  def expressions (p : Program) (env : List Param) : List Expr → Bool
    | [] => true
    | e :: es => expression p env e && expressions p env es
end

def initializer (p : Program) (env : List Param) (x : Param) : Bool :=
  match env.find? (·.id == "this") with
  | some ⟨_,.ptr t,false⟩ => (fields p t).contains x
  | _ => false

/- Sequences extend the current scope. Blocks restore it. Reject naked
    declarations in conditional or repeated code unless a real block
    removes them before the join or back edge. -/
mutual
  def statement (p : Program) (env : List Param) : Stmt → Option (List Param)
    | .skip | .ret none => some env
    | .seq ss => statements p env ss
    | .block ss => (statements p env ss).map fun _ => env
    | .decl x e | .arrayDecl x e =>
      if validType p x.ty && expression p env e then some (x :: env) else none
    | .fieldInit x e =>
      if initializer p env x && expression p env e then some env else none
    | .eval e | .ret (some e) => if expression p env e then some env else none
    | .branch e a b | .loop e a b _ =>
      if expression p env e && statement p env a == some env && statement p env b == some env
      then some env else none
    | _ => none

  def statements (p : Program) (env : List Param) : List Stmt → Option (List Param)
    | [] => some env
    | s :: ss => match statement p env s with
      | none => none
      | some next => statements p next ss
end

private def function (p : Program) (f : Func) : Bool :=
  !f.name.isEmpty && validType p f.result && f.params.all (fun x => validType p x.ty) &&
    (statement p f.params f.body).isSome

private def layout (p : Program) (r : Record) : Bool :=
  !r.name.isEmpty && r.virtuals.isEmpty && !r.virtualDtor && r.aggregateTails.isEmpty &&
    r.fields.all (fun x => validType p x.ty) &&
    match r.dtor with
    | none => true
    | some key => special p key r.name []

end Scope

/-- Record order, then function order with parameters before locals.
    No deduplication. Distinct declarations must already have distinct ids. -/
def ids (p : Program) : List String :=
  p.records.flatMap (fun r => r.fields.map Param.id) ++
  p.funcs.flatMap (fun f => (Scope.params f.params).map Param.id ++ Scope.locals f.body)

def eligible (p : Program) : Bool :=
  decide (ids p).Nodup && (ids p).all (fun x => !x.isEmpty && x != "this") &&
    decide (p.funcs.map Func.name).Nodup && decide (p.records.map Record.name).Nodup &&
    p.moduleLink.isNone && p.constantFns.isEmpty &&
    p.records.all (Scope.layout p) && p.funcs.all (Scope.function p)

namespace Scope

theorem distinct {p : Program} (ok : eligible p = true) : (ids p).Nodup := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.1.1.1.1.1.1.1

theorem noReceiver {p : Program} (ok : eligible p = true) : "this" ∉ ids p := by
  simp only [eligible,Bool.and_eq_true,List.all_eq_true] at ok
  intro h
  have bad := (ok.1.1.1.1.1.1.2 "this" h).2
  cases bad

theorem checked {p : Program} (ok : eligible p = true) {f : Func} (mem : f ∈ p.funcs) :
    (statement p f.params f.body).isSome = true := by
  simp only [eligible,function,Bool.and_eq_true,List.all_eq_true] at ok
  exact (ok.2 _ mem).2

end Scope
end Theseus.Framework.Assembly
