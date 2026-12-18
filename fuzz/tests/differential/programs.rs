// Each template has an independent oracle. Keep all signed intermediates small
// and compute in u32 only where the source requests unsigned arithmetic.
pub const SCALARS: u8 = 19;
pub const MEMORY: u8 = 6;

pub fn main_body(body: &str) -> String {
    format!("int main() {{ {body} }}")
}

pub fn scalar(family: u8, a: u8, n: u8, flag: bool) -> (String, u8) {
    let b = n + 1;
    let k = u8::from(flag);
    let sign = if flag { "-" } else { "" };
    match family {
        0 => {
            let reference = if flag { "&" } else { "" };
            (
                format!(
                    "int bump(int{reference} x) {{ x = x + 1; return x; }}
int main() {{ int x = {a}; int y = bump(x); return x + y; }}"
                ),
                2 * a + 1 + k,
            )
        }
        1 => (
            main_body(&format!(
                "int x = {a}; int& y = x; {{ int x = {n}; y = y + x; }} return x;"
            )),
            a + n,
        ),
        2 => (
            main_body(&format!(
                "int x = {a}; int i = 0; while (i < {n}) {{ x = x + i; i = i + 1; }} return x;"
            )),
            a + (0..n).sum::<u8>(),
        ),
        3 => (
            main_body(&format!(
                "int x = {a}; for (int i = 0; i < {n}; ++i) {{ if (i == 2) continue; if (i == 6) break; x = x + i; }} return x;"
            )),
            a + (0..n.min(6)).filter(|i| *i != 2).sum::<u8>(),
        ),
        4 => (
            format!(
                "int sum(int n) {{ if (n == 0) return 0; return n + sum(n - 1); }}
int main() {{ return {a} + sum({n}); }}"
            ),
            a + (1..=n).sum::<u8>(),
        ),
        5 => (
            main_body(&format!(
                "unsigned int x = 4294967295u; x = x + {b}u; return x + {a}u;"
            )),
            a + n,
        ),
        6 => (
            main_body(&format!(
                "int x = {sign}{a}; int y = {b}; return 100 + x / y + x % y;"
            )),
            {
                let x = if flag { -i32::from(a) } else { i32::from(a) };
                let y = i32::from(b);
                (100 + x / y + x % y) as u8
            },
        ),
        7 => (
            main_body(&format!(
                "int x = {a}; bool t = {flag}; if (t && ((x = x + 1) > 0)) x = x + {n}; else x = x + 2; return x;"
            )),
            a + if flag { 1 + n } else { 2 },
        ),
        8 => (
            main_body(&format!(
                "int x = {a}; bool t = {flag}; bool v = t || ((x = x + {b}) > 0); return x + v;"
            )),
            a + 1 + if flag { 0 } else { b },
        ),
        9 => (
            main_body(&format!(
                "bool t = {a}; unsigned int x = {n}; int y = {sign}{a}; return t + (x < y) * 2 + (!t) * 4;"
            )),
            u8::from(a != 0)
                + 2 * u8::from(if flag { a != 0 } else { n < a })
                + 4 * u8::from(a == 0),
        ),
        10 => (
            main_body(&format!(
                "int x = {a}; int i = {n}; do {{ ++x; --i; }} while (i > 0); return x;"
            )),
            a + n.max(1),
        ),
        11 => (
            main_body(&format!(
                "int x = {a}; int y = {n}; return x <= y ? y - x : x - y;"
            )),
            a.abs_diff(n),
        ),
        12 => (
            main_body(&format!(
                "unsigned int x = {a}u; return ((x << {n}) ^ (~x >> {b})) & 255u;"
            )),
            {
                let x = u32::from(a);
                ((x << n) ^ (!x >> b)) as u8
            },
        ),
        13 => (
            main_body(&format!(
                "int x = {a}; int y = x++; int z = --x; return x + y + z;"
            )),
            3 * a,
        ),
        14 => (
            main_body(&format!(
                "int x = {a}; int& y = x; (y = {n}) = x + 1; return x;"
            )),
            a + 1,
        ),
        15 => (
            main_body(&format!(
                "int x = {a}; int z = 0; bool t = (z != 0 && (x / z > 0)) || x >= {n}; return t;"
            )),
            u8::from(a >= n),
        ),
        16 => (
            main_body(&format!(
                "int x = {a}; x += {n}; x *= 2; x -= {n}; return x;"
            )),
            2 * a + n,
        ),
        17 => (
            main_body(&format!(
                "int x = {a}; int y = {n}; return (x | y) + (x & y) + ((x != y) && (x >= y));"
            )),
            a + n + u8::from(a > n),
        ),
        18 => (
            format!(
                "void add(int& x, int y) {{ x += y; return; }}
int main() {{ int x = {a}; add(x, {n}); return x; }}"
            ),
            a + n,
        ),
        _ => unreachable!(),
    }
}

pub fn memory(family: u8, a: u8, n: u8, flag: bool) -> (String, u8) {
    let i = n % 3;
    let after = [a, n, 0][i as usize] + 1;
    match family {
        0 => (
            main_body(&format!(
                "int x[{size}] = {{{a}, {n}}}; int* p = x; ++p[{i}]; return *(x + {i});",
                size = 3
            )),
            after,
        ),
        1 => (
            main_body(&format!(
                "int x = {a}; int* p = &x; *p = *p + {n}; return x;"
            )),
            a + n,
        ),
        2 => (
            main_body(&format!(
                "int* p = new int({a}); *p = *p + {n}; int y = *p; delete p; return y;"
            )),
            a + n,
        ),
        3 => (
            main_body(&format!(
                "int x = {a}; int* p = &x; unsigned long u = reinterpret_cast<unsigned long>(p); int* q = reinterpret_cast<int*>(u); return (q == p) && (*q == x);"
            )),
            1,
        ),
        4 => (
            main_body(&format!(
                "int x = {a}; int y = {n}; int* p = &x; int* q = {}; return p == q;",
                if flag { "&x" } else { "&y" }
            )),
            u8::from(flag),
        ),
        5 => (
            main_body(&format!(
                "int* p = new int[3]{{{a}, {n}, 0}}; ++p[{i}]; int y = p[{i}]; delete[] p; return y;"
            )),
            after,
        ),
        _ => unreachable!(),
    }
}

pub const OBJECTS: u8 = 6;

/// The destructors below have observable, non-commuting effects on an outer
/// object. Reading it tests when cleanup occurred as well as its order.
pub fn object(family: u8, a: u8, n: u8, flag: bool) -> (String, u8) {
    let guard = "struct G { int& x; G(int& r) : x(r) {} ~G() { ++x; } };";
    match family {
        0 => (
            format!(
                "struct S {{ int x; S(int v) : x(v) {{}} }};
int main() {{ S s({a}); s.x += {n}; return s.x; }}"
            ),
            a + n,
        ),
        1 => (
            format!(
                "{guard}
int main() {{ int y = {a}; {{ G g(y); y += {n}; }} return y; }}"
            ),
            a + n + 1,
        ),
        2 => (
            format!(
                "struct G {{ int* p; G(int* q) : p(q) {{}} ~G() {{ *p += {n}; }} }};
int main() {{ int y = {a}; G{{&y}}; return y; }}"
            ),
            a + n,
        ),
        3 => (
            format!(
                "struct S {{ int x; S(int v) : x(v) {{}} S(const S& s) : x(s.x+1) {{}} }};
int main() {{ S s({a}); S t(s); t.x += {n}; return s.x + t.x; }}"
            ),
            2 * a + n + 1,
        ),
        4 => (
            format!(
                "struct S {{ int x; S(int v) : x(v) {{}} S(S&& s) : x(s.x) {{ s.x = {n}; }} }};
int main() {{ S s({a}); S t(static_cast<S&&>(s)); return s.x + t.x; }}"
            ),
            a + n,
        ),
        5 => {
            let sequence = if flag {
                "G g(y); D d(y);"
            } else {
                "D d(y); G g(y);"
            };
            (
                format!(
                    "{guard}
struct D {{ int& x; D(int& r) : x(r) {{}} ~D() {{ x *= 2; }} }};
int main() {{ int y = {a}; {{ {sequence} }} return y; }}"
                ),
                if flag { 2 * a + 1 } else { 2 * (a + 1) },
            )
        }
        _ => unreachable!(),
    }
}

pub type Trace = (u32, Vec<(u8, u8)>);

/// A generated sequence of assignments can be shortened by dropping arbitrary
/// operations. Every prefix keeps x initialized and every divisor is positive.
pub fn trace((mut x, operations): Trace) -> (String, u8) {
    let mut body = format!("unsigned int x = {x}u; ");
    for (kind, n) in operations {
        let k = u32::from(n);
        let (op, next) = match kind {
            0 => (format!("x += {k}u; "), x.wrapping_add(k)),
            1 => (format!("x -= {k}u; "), x.wrapping_sub(k)),
            2 => (format!("x *= {k}u; "), x.wrapping_mul(k)),
            3 => (format!("x /= {}u; ", k + 1), x / (k + 1)),
            4 => (format!("x %= {}u; ", k + 1), x % (k + 1)),
            5 => (format!("x <<= {k}; "), x << k),
            6 => (format!("x >>= {k}; "), x >> k),
            7 => (format!("x &= ~{k}u; "), x & !k),
            8 => (format!("x ^= {k}u; "), x ^ k),
            9 => (format!("x |= {k}u; "), x | k),
            10 => (
                format!("x = static_cast<int>(x) >> {k}; "),
                ((x as i32) >> k) as u32,
            ),
            _ => unreachable!(),
        };
        body.push_str(&op);
        x = next;
    }
    // Make changes in any byte visible through the eight-bit process exit status.
    body.push_str("return (x ^ (x >> 8) ^ (x >> 16) ^ (x >> 24)) & 255u;");
    (
        main_body(&body),
        x.to_le_bytes().into_iter().fold(0, |a, b| a ^ b),
    )
}

pub const MIXED: u8 = 6;

pub fn mixed(family: u8, a: u8, n: u8, flag: bool) -> (String, Vec<u8>) {
    let i = n % 3;
    match family {
        0 => (
            format!("struct Counter {{
  int& x;
  Counter(int& y) : x(y) {{}}
  void add(int d) {{ x += d; }}
  ~Counter() {{ ++x; }}
}};
void fill(int& y, int n) {{
  if (n == 0) return;
  Counter c(y);
  c.add(n);
  fill(y, n - 1);
}}
int main() {{ int x = {a}; fill(x, {n}); return x; }}"),
            vec![a + (1..=n).sum::<u8>() + n],
        ),
        1 => (
            main_body(&format!("int* p = new int[3]{{}}; int& r = p[{i}]; r = {a};
{{ int& y = p[{i}]; y += {n}; }} int z = r; delete[] p; return z;")),
            vec![a + n],
        ),
        2 => (
            format!("int sum(int* p, int n) {{ if (n == 0) return 0; return p[n-1] + sum(p, n-1); }}
int main() {{ int* p = new int[3]{{{a}, {n}, 1}}; int z = sum(p, 3); delete[] p; return z; }}"),
            vec![a + n + 1],
        ),
        3 => (
            format!("int check(int* p) {{
  unsigned long u = reinterpret_cast<unsigned long>(p);
  int* q = reinterpret_cast<int*>(u);
  return p == q;
}}
int main() {{ int x[3] = {{{a}, {n}, 0}}; return check(x + {i}); }}"),
            vec![1],
        ),
        4 => {
            // [expr.eq] grants either result for a one-past pointer compared
            // with the beginning of a distinct complete object, even on LP64.
            let cmp = if flag { "==" } else { "!=" };
            (main_body(&format!("int x = {a}; int y = {n}; return &x + 1 {cmp} &y;")), vec![0, 1])
        }
        5 => (
            format!("struct S {{ int x; void add(int n) {{ x += n; }} }};
int main() {{ S s{{{a}}}; S& r = s; {{ S saved = s; r.add({n}); if (saved.x != {a}) return 255; }} return s.x; }}"),
            vec![a + n],
        ),
        _ => unreachable!(),
    }
}

// [intro.execution] permits any order of the four executions, including
// orders that alternate between the two sides of the outer addition.
pub fn scheduled_calls(offset: u8) -> (String, Vec<u8>) {
    fn orders(prefix: u16, digits: &mut [u8], outcomes: &mut Vec<u8>) {
        if digits.is_empty() {
            outcomes.push((prefix % 251) as u8);
            return;
        }
        for j in 0..digits.len() {
            digits.swap(0, j);
            orders(
                10 * prefix + u16::from(digits[0]),
                &mut digits[1..],
                outcomes,
            );
            digits.swap(0, j);
        }
    }
    let [a, b, c, d] = [1, 2, 3, 4].map(|n| n + offset);
    let source = format!(
        "int mark(int& s, int x) {{ s=10*s+x; return x; }}
int main() {{
  int s=0; int n=(mark(s,{a})+mark(s,{b}))+(mark(s,{c})+mark(s,{d}));
  return s%251;
}}"
    );
    let mut allowed = Vec::with_capacity(24);
    orders(0, &mut [a, b, c, d], &mut allowed);
    allowed.sort_unstable();
    allowed.dedup();
    (source, allowed)
}
