// N4861 [basic.life]/1,5–8, [expr.call]/5, [expr.new]/22–25, [new.delete.placement].
// Each placement exactly overlays a complete mutable int with another int.
// CWG 2721 places storage reuse before evaluation of the initializer.
// Defined cases read only independent objects during that interval.
pub const SHAPES: u8 = 34;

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
        16 => (
            format!(
                "int y = {b}; int* p = &x; {end}int* q = ::new (&x) int(y + {step});
  return q == p ? *p + 1 : 0;"
            ),
            b + step + 1,
        ),
        // Capture the old value before allocation. The initializer can
        // still use the copy even when the old lifetime ended explicitly.
        17 => (
            format!(
                "int& r = x; unsigned saved = r; {end}::new (&x) int(saved + {step});
  return r + 1;"
            ),
            a + step + 1,
        ),
        18 => (
            format!(
                "int i = {b}; {end}int* q = ::new (&x) int{{i++}};
  return i == {} ? *q + 1 : 0;",
                b + 1
            ),
            b + 1,
        ),
        19 => {
            let left = a.is_multiple_of(2);
            let (i, j, value) = if left {
                (b + 1, c, b)
            } else {
                (b, c + 1, c + 1)
            };
            (
                format!(
                    "int i = {b}; int j = {c}; bool left = {left}; {end}
  ::new (&x) int(left ? i++ : ++j);
  return i == {i} && j == {j} ? x + 1 : 0;"
                ),
                value + 1,
            )
        }
        20 => (
            format!("double y = {b}.75; {end}::new (&x) int(y); return x + 1;"),
            b + 1,
        ),
        21 => (
            format!(
                "int i = {b}; {end}int* q = ::new (&x) int((i += {step}, i + {c}));
  return i == {} ? *q + 1 : 0;",
                b + step
            ),
            b + step + c + 1,
        ),
        // Placement delete leaves the storage available after a throw.
        // Only its address is used until another placement succeeds.
        22 => (
            format!(
                "int* p = &x; int y = {b}; {end}
  try {{ ::new (&x) int((throw {c}, {a})); return 0; }}
  catch (int code) {{
    if (code != {c} || &x != p) return 0;
    int* q = ::new (&x) int(y + {step}); return *q + 1;
  }}"
            ),
            b + step + 1,
        ),
        23 => {
            let fail = a.is_multiple_of(2);
            (
                format!(
                    "bool fail = {fail}; int i = {b}; {end}
  try {{
    int* q = ::new (&x) int(fail ? throw {c} : ++i);
    return !fail && i == {} ? *q + 1 : 0;
  }} catch (int code) {{
    if (!fail || code != {c} || i != {b}) return 0;
    int* q = ::new (&x) int(i); return *q + 1;
  }}",
                    b + 1
                ),
                b + 1 + u8::from(!fail),
            )
        }
        24 => (
            format!(
                "int saved = x; int i = 0; {end}
  try {{ ::new (&x) int((++i, throw {b}, {c})); return 0; }}
  catch (int code) {{
    if (code != {b} || i != 1) return 0;
    int* q = ::new (&x) int(saved + {step}); return *q + 1;
  }}"
            ),
            a + step + 1,
        ),
        25 => (
            format!(
                "int i = {b}; {end}int* p = ::new (&x) int(i++);
  int saved = *p; int* q = ::new (&x) int(i + {step});
  return saved == {b} && *p == *q ? *q + 1 : 0;"
            ),
            b + step + 2,
        ),
        // [expr.new]/22.1, [dcl.init]/7.3, [basic.indet]/1–2. An omitted
        // initializer starts a lifetime. The first assignment supplies
        // the value, whether through the name, an alias or the result.
        26 => (
            format!(
                "int* p = &x; {end}int* q = ::new (&x) int;
  if (q != p) return 0;
  x = {b}; return *q + 1;"
            ),
            b + 1,
        ),
        27 => (
            format!("int& r = x; {end}int* q = ::new (&x) int; r = {b}; return *q + 1;"),
            b + 1,
        ),
        28 => (
            format!("int* p = &x; int& r = x; {end}::new (&x) int; *p = {c}; return r + 1;"),
            c + 1,
        ),
        29 => (
            format!("int* p = &x; {end}int* q = ::new (&x) int; *q = {b}; return *p + {step};"),
            b + step,
        ),
        // The next replacement value-initializes the same storage. Its
        // zero must be observable even through the preceding pointer.
        30 => {
            let zero = if explicit { "int()" } else { "int{}" };
            (
                format!(
                    "{end}int* p = ::new (&x) int; *p = {};
  if (x != {}) return 0;
  ::new (&x) {zero}; return *p + {step};",
                    b + 1,
                    b + 1
                ),
                step,
            )
        }
        // A scalar may end without ever receiving a value.
        31 => (
            format!(
                "{end}int* p = ::new (&x) int; x.~I();
  ::new (&x) int({c}); return *p + 1;"
            ),
            c + 1,
        ),
        32 => (
            format!(
                "{end}try {{ ::new (&x) int((throw {c}, {b})); return 0; }}
  catch (int code) {{
    if (code != {c}) return 0;
    int* q = ::new (&x) int; *q = code + {step}; return *q;
  }}"
            ),
            c + step,
        ),
        33 => (
            format!(
                "{end}int* p = ::new (&x) int; *p = {b}; int saved = *p;
  int* q = ::new (&x) int; *p = saved + {step}; return *q;"
            ),
            b + step,
        ),
        _ => unreachable!(),
    };
    let decl = if matches!(kind, 12 | 29) {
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
        // Reuse has ended x before any of these initializer reads.
        "int x = 1; ::new (&x) int(x); return 0;",
        "int x = 1; int& r = x; ::new (&x) int(r + 1); return 0;",
        "int x = 1; int* p = &x; ::new (&x) int(*p); return 0;",
        // A failed initialization neither starts a new lifetime nor
        // restores the old one.
        "int x = 1; try { ::new (&x) int((throw 7, 2)); } catch (int) {} return x;",
        "int x = 1; int& r = x; try { ::new (&x) int((throw 7, 2)); } catch (int) { return r; } return 0;",
        "int x = 1; int* p = &x; try { ::new (&x) int((throw 7, 2)); } catch (int) {} return *p;",
    ]
    .into_iter()
    .map(|body| (main_body(body), "outside its lifetime"))
    // These reads reach a live int. A previous generation's value
    // cannot substitute for the missing first write.
    .chain(
        [
            "int x = 1; ::new (&x) int; return x;",
            "int x = 1; int& r = x; x.~I(); ::new (&x) int; return r;",
            "int x = 1; int* p = &x; ::new (&x) int; return *p;",
            "int x = 1; int* q = ::new (&x) int; return *q;",
            "int x = 1; ::new (&x) int; x += 1; return 0;",
            "int x = 1; int* p = ::new (&x) int{}; ::new (&x) int; return *p;",
            "int x = 1; try { ::new (&x) int((throw 7, 2)); }
  catch (int) { int* q = ::new (&x) int; return *q; } return 0;",
        ]
        .into_iter()
        .map(|body| (main_body(body), "read of indeterminate value")),
    )
    .collect()
}

// [dcl.init.ref]/5, [expr.cond]/5, [basic.life]/7–8. A reference binds
// once to a particular lvalue. Its own scope and spelling cannot change
// which complete object is replaced. Keep the original generator stable.
pub const REFERENCE_SHAPES: u8 = 12;

pub fn reference(kind: u8, a: u8, k: u8, explicit: bool) -> (String, u8) {
    // Distinct ranges separate the two owners and the new value. Zero
    // signals a failed identity, preservation or sequencing check.
    let y = a + 64;
    let value = a + 128;
    let step = k + 1;
    let end = if explicit { "r.~I(); " } else { "" };
    let left = a.is_multiple_of(2);
    let (selected, other) = if left { ("x", "y") } else { ("y", "x") };
    let untouched = if left { y } else { a };
    let (body, expected) = match kind {
        0 => (
            format!(
                "int& r = x; int* p = &x; {end}int* q = ::new (&r) int{{{value}}};
  return q == p && *p == r ? x + {step} : 0;"
            ),
            value + step,
        ),
        1 => (
            format!(
                "int& r = x; int& s = r; {end}int* q = ::new (&s) int;
  r = {value}; return *q == x ? s + {step} : 0;"
            ),
            value + step,
        ),
        2 => (
            format!(
                "int& r = x; {end}::new (&r) int(); x += {step};
  if (r != {step}) return 0;
  r.~I(); ::new (&x) int{{{value}}}; return r;"
            ),
            value,
        ),
        // The reference dies in the inner scope. The replacement does not.
        3 => (
            format!(
                "int* p = &x;
  {{ int& r = x; int x = {y}; {end}::new (&r) int(x + {step}); }}
  return *p == x ? x : 0;"
            ),
            y + step,
        ),
        4 => (
            format!(
                "int& r = x; int y = {y};
  {{ int& r = y; {end}::new (&r) int({value}); }}
  {end}::new (&r) int{{}}; return x == 0 ? y + {step} : 0;"
            ),
            value + step,
        ),
        5 => (
            format!(
                "int y = {y}; bool pick = {left}; int& r = pick ? x : y;
  pick = !pick; {end}::new (&r) int({value});
  return {other} == {untouched} ? {selected} + {step} : 0;"
            ),
            value + step,
        ),
        6 => (
            format!(
                "int y = {y}; int calls = 0; int& r = ++calls == 1 ? x : y;
  {end}::new (&r) int({value}); if (x != {value}) return 0;
  r.~I(); ::new (&r) int(y + {step});
  return calls == 1 && y == {y} ? x : 0;"
            ),
            y + step,
        ),
        7 => (
            format!(
                "int& r = x; int& s = r; {end}int* p = ::new (&r) int({value});
  s.~I(); ::new (&s) int({y}); *p += {step}; return x;"
            ),
            y + step,
        ),
        // Only the address is used during the gap. The retry can go
        // through a different alias than the failed reservation.
        8 => (
            format!(
                "int& r = x; int& s = r; int n = 0; {end}
  try {{ ::new (&r) int((++n, throw {value}, 0)); return 0; }}
  catch (int code) {{
    int* q = ::new (&s) int(code + {step});
    return n == 1 && q == &x ? *q : 0;
  }}"
            ),
            value + step,
        ),
        9 => (
            format!(
                "int y = {y}; int& r = x; int& s = y; {end}
  try {{ ::new (&r) int(*::new (&s) int((throw {value}, 0))); return 0; }}
  catch (int code) {{
    int* p = ::new (&x) int(code);
    int* q = ::new (&s) int({step});
    return *p + *q;
  }}"
            ),
            value + step,
        ),
        10 => (
            format!(
                "int y = {y}; bool pick = {left}; int& r = pick ? x : y;
  int& s = pick ? y : x; {end}::new (&r) int(s + {step});
  return {other} == {untouched} ? {selected} : 0;"
            ),
            untouched + step,
        ),
        11 => (
            format!(
                "int& r = x; int* p = &r; {end}::new (&r) int({value});
  r.~I(); return &x == p ? {step} : 0;"
            ),
            step,
        ),
        _ => unreachable!(),
    };
    (main_body(&format!("int x = {a}; {body}")), expected)
}

pub fn reference_invalid() -> Vec<(String, &'static str)> {
    [
        "int x = 1; int& r = x; r.~I(); return x;",
        "int x = 1; int& r = x; int& s = r; s.~I(); r = 3; return 0;",
        "int x = 1; int y = 2; bool pick = false; int& r = pick ? x : y; r.~I(); return y;",
        "int x = 1; int& r = x; ::new (&r) int(x); return 0;",
        "int x = 1; int* p = &x; int& r = x; ::new (&r) int(*p); return 0;",
        "int x = 1; int& r = x; try { ::new (&r) int((throw 7, 2)); } catch (int) {} return x;",
        "int* p = nullptr; { int x = 1; int& r = x; p = ::new (&r) int(2); } return *p;",
    ]
    .into_iter()
    .map(|body| (main_body(body), "outside its lifetime"))
    .chain(
        [
            "int x = 1; int& r = x; ::new (&r) int; return x;",
            "int x = 1; int& r = x; int& s = r; r.~I(); ::new (&s) int; return r;",
        ]
        .into_iter()
        .map(|body| (main_body(body), "read of indeterminate value")),
    )
    .collect()
}
