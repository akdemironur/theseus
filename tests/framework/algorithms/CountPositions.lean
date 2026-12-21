import CountSelection

/-! The original position table is a test oracle outside the provider.
The controls change an expression in a selected function. They keep
the same parameter list, ABI key, function order and the other functions. -/
namespace Theseus.Tests.CountPositions
open Framework Framework.Algorithm Framework.Algorithm.Count CountSelection

private def header (pos : String) := "examples/deterministic/count.hpp:" ++ pos

private def oracle : Sites where
  deref := header "8:39"
  readField := header "8:40"
  increment := header "10:5"
  writeField := header "10:7"
  selfRef := header "11:12"
  selfPtr := header "11:13"
  first := header "13:55"
  other := header "13:66"
  initial := header "20:14"
  test := header "21:10"
  receiver := header "21:13"
  stop := header "21:16"
  compare := header "22:9"
  cursor := header "22:10"
  key := header "22:16"
  bump := header "22:21"
  counter := header "22:23"
  advance := header "23:5"
  advanceArg := header "23:7"
  result := header "25:10"

theorem original (t : Library.Search.Scalar) (r : Library.Search.Mode) :
    (dict t r).sites = oracle := by cases t <;> cases r <;> rfl

def d := dict .signed .object
def selectedBody := (selected .signed .object).fn
def deref := cpp_select% (select Pair.a_declarations (.method d.cls "operator*"))
def inc := cpp_select% (select Pair.a_declarations (.method d.cls "operator++"))
def cmp := cpp_select% (select Pair.a_declarations (.method d.cls "operator!="))

def labels (f : Func) (op : Func := deref.fn) :=
  positions .object f selectedBody op inc.fn cmp.fn

def altered (pos : String) (n : Int) : Func :=
  match selectedBody.body with
  | .block (.seq [.decl p (.lit i _)] :: tail) =>
    {selectedBody with body := .block (.seq [.decl p (.lit {i with atLoc := pos} n)] :: tail)}
  | _ => selectedBody

def replacement (f : Func) : Program :=
  {Pair.a with funcs := Pair.a.funcs.set (index .signed .object) f}

def initialized (pos : String) (n : Int) : Definition (replacement (altered pos n)) :=
  ⟨d.name,altered pos n,rfl⟩

theorem missing :
    labels {selectedBody with body := .skip} =
      .error ["missing expression",d.name,toString [0,0,0]] ∧
    labels (altered "" 0) = .error ["missing location",d.name,toString [0,0,0]] := ⟨rfl,rfl⟩

def updated : Dict := {d with sites := {d.sites with initial := d.sites.result}}

theorem moved :
    labels (altered d.sites.result 0) = .ok updated.sites ∧
    (initialized d.sites.result 0).fn = updated.fn ∧
    ¬ Accepted (replacement (altered d.sites.result 0)) d := by
  refine ⟨rfl,rfl,?_⟩
  intro h
  have eq := h.selected (initialized d.sites.result 0) rfl
  have loc := congrArg (fun f => match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
    | some (.expr e) => e.info.atLoc | _ => "") eq
  exact (by decide : d.sites.result ≠ d.sites.initial) loc

theorem wrongLiteral :
    labels (altered d.sites.initial 1) = .ok d.sites ∧
    ¬ Accepted (replacement (altered d.sites.initial 1)) d := by
  refine ⟨rfl,?_⟩
  intro h
  have eq := h.selected (initialized d.sites.initial 1) rfl
  have literal := congrArg (fun f => match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
    | some (.expr (.lit _ n)) => n | _ => 0) eq
  exact (by decide : (1 : Int) ≠ 0) literal

def changed : Func :=
  match deref.fn.body with
  | .seq [.block [.ret (some (.unary i _ post arg))]] =>
    {deref.fn with body := .seq [.block [.ret (some (.unary i "+" post arg))]]}
  | _ => deref.fn

def operatorProgram : Program := {Pair.a with funcs := Pair.a.funcs.set 3 changed}

theorem wrongOperator :
    Pair.a.funcs[3]? = some deref.fn ∧ labels selectedBody changed = .ok d.sites ∧
    operatorProgram.funcs.find? (·.name == d.name) = some d.fn ∧
    ¬ Accepted operatorProgram d := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  have found : operatorProgram.funcs.find? (·.name == d.read) = some changed := rfl
  have required := h.operator d.deref (by exact List.Mem.head _)
  have eq := Option.some.inj (found.symm.trans required)
  have op := congrArg (fun f => match (Occurrence.Node.stmt f.body).atPath [0,0,0] with
    | some (.expr (.unary _ tag ..)) => tag | _ => "") eq
  exact (by decide : "+" ≠ "*") op

#print axioms original
#print axioms missing
#print axioms moved
#print axioms wrongLiteral
#print axioms wrongOperator
end Theseus.Tests.CountPositions
