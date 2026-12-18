// N4861 [basic.life]/5–8, [expr.call]/5, [expr.new], [new.delete.placement].
// Each placement exactly overlays a complete mutable int with another int.
// A replacement initializer is always independent of the previous object.
pub const SHAPES: u8 = 16;

fn main_body(body: &str) -> String {
    format!("#include <new>\nint main() {{\n  using I = int;\n  {body}\n}}")
}

pub fn placement(kind: u8, a: u8, k: u8, explicit: bool) -> (String, u8) {
    let step = k + 1;
    let b = (a + step) % 64;
    let c = (b + 17) % 64;
    let end = if explicit { "x.~I(); " } else { "" };
    let place = format!("::new (&x) int{{{b}}}");
    // The three selected literals a, b and c are distinct. A failed identity or
    // order check returns zero, outside every positive case's oracle.
    let (body, expected) = match kind {
        0 => (format!("{end}{place}; return x + 1;"), b + 1),
        1 => (format!("int* p = &x; {end}{place}; return *p + 1;"), b + 1),
        2 => (format!("int& r = x; {end}{place}; return r + 1;"), b + 1),
        3 => (
            format!("int* p = &x; {end}int* q = {place}; return q == p ? *q + 1 : 0;"),
            b + 1,
        ),
        4 => (
            format!("int& r = x; int* p = &r; {end}{place}; *p += {step}; return r;"),
            b + step,
        ),
        5 => (
            format!("int& r = x; {end}int* q = {place}; r += {step}; return *q;"),
            b + step,
        ),
        // A saved value is independent of the name and all old aliases.
        6 => (
            format!("int* p = &x; int before = *p; {end}{place}; return before + x + 1;"),
            a + b + 1,
        ),
        // Both empty initializer forms value-initialize the new int.
        7 => (
            format!("int* p = &x; {end}::new (&x) int(); *p += {step}; return x;"),
            step,
        ),
        8 => (
            format!("int& r = x; {end}int* q = ::new (&x) int{{}}; *q += {step}; return r;"),
            step,
        ),
        // A pointer from generation one and a reference from generation
        // two must both designate generation three.
        9 => (
            format!(
                "int* p = &x; {end}int* q = {place}; int& later = *q;
  if (*p != {b}) return 0;
  x.~I(); ::new (&x) int{{{c}}}; *p += {step}; return later;"
            ),
            c + step,
        ),
        10 => (
            format!(
                "int& r = x; {end}int* q = {place};
  if (r != {b}) return 0;
  ::new (&x) int{{{c}}}; *q += {step}; return r;"
            ),
            c + step,
        ),
        // The matching spelling in an inner scope has a different owner.
        11 => (
            format!(
                "int* p = &x; int n = 0;
  {{ int x = {a}; {end}{place}; n = x; }}
  return *p + n + 1;"
            ),
            a + b + 1,
        ),
        // Default initialization starts a lifetime without producing a
        // determinate value. Only the replacement is read.
        12 => (format!("int* p = &x; {end}{place}; return *p + 1;"), b + 1),
        // The storage remains available after a pseudo-destructor call.
        // Comparing these addresses never reads the ended object's value.
        13 => {
            let addr = if explicit { "&r" } else { "&x" };
            (
                format!("int& r = x; int* p = &r; x.~I(); return {addr} == p ? {step} : 0;"),
                step,
            )
        }
        14 => (format!("{end}return *({place}) + 1;"), b + 1),
        15 => (
            format!(
                "int* p = &x; {end}if (&x != p) return 0;
  {{ int* q = {place}; if (q != p) return 0; }}
  int& r = *p; r += {step}; return x;"
            ),
            b + step,
        ),
        _ => unreachable!(),
    };
    let decl = if kind == 12 {
        "int x;".to_string()
    } else {
        format!("int x = {a};")
    };
    (main_body(&format!("{decl} {body}")), expected)
}

// These programs run only in Lean. Neither a retained alias nor a store
// through it can start the next lifetime of the ended scalar.
pub fn invalid() -> Vec<(String, &'static str)> {
    [
        "int x = 1; x.~I(); return x;",
        "int x = 1; x.~I(); x = 2; return 0;",
        "int x = 1; int* p = &x; x.~I(); return *p;",
        "int x = 1; int& r = x; x.~I(); r = 2; return 0;",
        "int x = 1; int& r = x; ::new (&x) int{2}; x.~I(); return r;",
        "int x = 1; int* p = ::new (&x) int{2}; x.~I(); *p = 3; return 0;",
        "int* p = nullptr; { int x = 1; p = ::new (&x) int{2}; } return *p;",
    ]
    .into_iter()
    .map(|body| (main_body(body), "outside its lifetime"))
    .collect()
}
