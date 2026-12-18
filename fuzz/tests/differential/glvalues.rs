// N4861 [class.temporary]/4,6–7, [expr.cond] and [expr.comma].
// Distinguish glvalue paths to a temporary from ordinary reference
// returns. No program inspects a referent whose lifetime has ended.
pub const SHAPES: u8 = 18;
const TAG: &str = "struct D { int* p; int id; ~D() { *p *= 2; *p += id; } };";
const PASS: &str = "const D& pass(const D& d) { return d; }";
const ARRAY: &str = "using A=D[2];";
const FIELD: &str = "struct F { int* p; int id; int data[2]; ~F() { *p *= 2; *p += id; } };";
const DERIVED: &str = "struct V : D { int* q; int tag; ~V() { *q *= 2; *q += tag; } };";

pub fn glvalues(kind: u8, a: u8, k: u8, pick: bool) -> (String, u8) {
    let x = k + 1 + u8::from(pick);
    let y = x + 10;
    let z = x + 20;
    let chosen = if pick { x } else { z };
    let index = usize::from(a % 2);
    let elem = [x, y][index];
    let temp = format!("D{{&n,{x}}}");
    let cast = format!("static_cast<const D&>({temp})");
    let array = format!("A{{{{&n,{x}}},{{&n,{y}}}}}");
    let derived = format!("V{{{{&n,{x}}},&n,{y}}}");
    // An array destroys element 1 then 0. The derived destructor also
    // records y before its base records x.
    let both = 2 * y + x;
    let selected = if pick { x } else { 0 };
    // Observe the full-expression cleanup, then exit the reference's
    // scope. A pre-existing local is destroyed last, in the outer block.
    let test = |extra: &str, local: bool, init: String, early: u8, check: String, end: u8| {
        let decl = if local {
            format!("D local{{&n,{z}}};")
        } else {
            String::new()
        };
        let source = format!(
            "{TAG}
{extra}
int main() {{
  int n=0;
  bool pick={pick};
  {{
    {decl}
    {{
      {init}
      if (n!={early}) return 255;
      {check}
    }}
    if (n!={end}) return 255;
  }}
  return n+{a};
}}"
        );
        let log = if local { 2 * end + z } else { end };
        (source, log + a)
    };
    let value = |v| format!("if (r!={v}) return 255;");
    let id = |v| format!("if (r.id!={v}) return 255;");
    match kind {
        0 => test(
            "",
            true,
            format!("const D& r=pick ? {cast} : local;"),
            0,
            format!("if (r.id!={chosen} || (&r==&local)==pick) return 255;"),
            selected,
        ),
        // The temporary is on the other arm. The writes make evaluating
        // both alternatives observable independently of destruction.
        1 => test(
            "",
            true,
            format!(
                "int count=0;
      const D& r=pick ? (count+=1,local) : (count+=2,{cast});"
            ),
            0,
            format!(
                "if (count!={} || r.id!={}) return 255;",
                if pick { 1 } else { 2 },
                if pick { z } else { x }
            ),
            if pick { 0 } else { x },
        ),
        // Same-category glvalue arms preserve the selected member.
        2 => test(
            "",
            true,
            format!("const int& r=pick ? {temp}.id : static_cast<int&&>(local.id);"),
            0,
            value(chosen),
            selected,
        ),
        3 => test(
            "",
            true,
            format!("const int& r=pick ? static_cast<const int&>({temp}.id) : local.id;"),
            0,
            value(chosen),
            selected,
        ),
        // Mixing an xvalue and an lvalue yields an int prvalue here.
        // Only the copied integer survives the initializer.
        4 => test(
            "",
            true,
            format!("const int& r=pick ? {temp}.id : local.id;"),
            selected,
            value(chosen),
            selected,
        ),
        // Passing a temporary through a function loses the direct path.
        // Inspect only the external log after a potentially short binding.
        5 => test(
            PASS,
            false,
            format!("const D& r=pick ? {cast} : pass(D{{&n,{y}}});"),
            if pick { 0 } else { y },
            String::new(),
            if pick { x } else { y },
        ),
        6 => test(
            "",
            true,
            format!("const D& r=(D{{&n,{y}}},pick ? {cast} : local);"),
            y,
            id(chosen),
            if pick { both } else { y },
        ),
        // Only the right operand of a glvalue comma can extend. With a
        // reference-returning call both temporaries expire in reverse order.
        7 => {
            let right = if pick { cast } else { format!("pass({temp})") };
            let end = if pick { both } else { 2 * x + y };
            test(
                PASS,
                false,
                format!("const D& r=(D{{&n,{y}}},{right});"),
                if pick { y } else { end },
                String::new(),
                end,
            )
        }
        8 => test(
            "",
            false,
            format!("const int& r=(D{{&n,{y}}},{temp}.id);"),
            y,
            value(x),
            both,
        ),
        9 => test(
            ARRAY,
            true,
            format!("const D& r=pick ? {array}[{index}] : static_cast<D&&>(local);"),
            0,
            id(if pick { elem } else { z }),
            if pick { both } else { 0 },
        ),
        // A reference to one element extends the complete F, including
        // the array. The discarded comma operand is cleaned up earlier.
        10 => test(
            FIELD,
            false,
            format!("const int& r=(D{{&n,{z}}},F{{&n,{x},{{{x},{y}}}}}.data[{index}]);"),
            z,
            value(elem),
            2 * z + x,
        ),
        // Built-in subscripting of an array and indirection through a
        // computed pointer reach the same element by different paths.
        // Use offset 1 here. GCC 15 treats pointer addition by zero as
        // extending, a separate disagreement tracked as D45.
        11 => test(
            ARRAY,
            false,
            format!("const D& r=pick ? static_cast<const D&>({array}[1]) : *({array}+1);"),
            if pick { 0 } else { both },
            String::new(),
            both,
        ),
        12 => test(
            FIELD,
            false,
            format!(
                "int local[2]={{{z},{y}}};
      const int (&r)[2]=pick ? F{{&n,{x},{{{x},{y}}}}}.data : static_cast<int(&&)[2]>(local);"
            ),
            0,
            format!("if (r[0]!={chosen} || r[1]!={y}) return 255;"),
            selected,
        ),
        // Reference binding to a base subobject keeps the complete V.
        13 => {
            let init = if pick {
                format!("const D& r={derived};")
            } else {
                format!("D&& r=static_cast<D&&>({derived});")
            };
            test(DERIVED, false, init, 0, id(x), both)
        }
        14 => test(
            DERIVED,
            true,
            format!("const D& r=pick ? static_cast<const D&>({derived}) : local;"),
            0,
            id(chosen),
            if pick { both } else { 0 },
        ),
        15 => test(
            DERIVED,
            false,
            format!("const int& r={derived}.D::id;"),
            0,
            value(x),
            both,
        ),
        16 => test(
            &format!("{DERIVED}\n{PASS}"),
            false,
            format!("const D& r=pick ? static_cast<const D&>({derived}) : pass({derived});"),
            if pick { 0 } else { both },
            String::new(),
            both,
        ),
        // A throwing alternative cannot create or extend the other arm.
        17 => (
            format!(
                "{TAG}
int main() {{
  int n=0;
  bool pick={pick};
  try {{
    const D& r=pick ? {cast} : throw {y};
    if(n!=0 || r.id!={x}) return 255;
  }} catch(int code) {{ if(n!=0) return 255; return code+{a}; }}
  return n+{a};
}}"
            ),
            if pick { x + a } else { y + a },
        ),
        _ => unreachable!(),
    }
}

// No native execution. Each reference is used after its own referent
// expires, even though some alternative branches would be valid.
pub fn invalid() -> Vec<(String, &'static str)> {
    [
        "const D& r=false?static_cast<const D&>(D{7}):pass(D{1});return r.id;",
        "const D& r=*(A{{7},{9}}+0);return r.id;",
        "const D& r=(D{4},pass(D{7}));return r.id;",
        "const D* p=nullptr;{const D& r=true?static_cast<const D&>(D{1}):local;p=&r;}return p->id;",
    ]
    .into_iter()
    .map(|stmt| {
        (
            format!("struct D{{int id;}};\n{PASS}\n{ARRAY}\nint main(){{D local{{4}};{stmt}}}"),
            "object outside its lifetime",
        )
    })
    .collect()
}
