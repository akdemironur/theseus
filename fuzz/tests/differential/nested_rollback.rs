// [class.base.init], [except.ctor], [class.dtor]. The only throw comes
// from the owner constructor body, after both direct members complete.
pub const SHAPES: u8 = 2;

pub fn defined(kind: u8, a: u8, k: u8, reversed: bool) -> (String, u8) {
    let start = a / 2;
    let bias = 1 + a % 2;
    let delta = 1 + k;
    // Last assigns 2*n+bias, First adds delta. Reverse declaration order
    // determines the composition independently of written initializer order.
    // The expected range is 2..=82. Even an erroneous extra Owner destructor
    // would leave the result in 100..=220, disjoint from every valid answer.
    let (fields, expected) = match kind {
        0 => ("First first; Last last;", 2 * start + bias + delta),
        1 => ("Last last; First first;", 2 * (start + delta) + bias),
        _ => unreachable!(),
    };
    let init = if (kind == 1) ^ reversed {
        "last(value), first(value)"
    } else {
        "first(value), last(value)"
    };
    let source = format!(
        "struct First {{
  int& n;
  explicit First(int& value) : n(value) {{}}
  ~First() {{ n += {delta}; }}
}};
struct Last {{
  int& n;
  explicit Last(int& value) : n(value) {{}}
  ~Last() noexcept(false) {{ n = 2*n + {bias}; }}
}};
struct Owner {{
  {fields}
  explicit Owner(int& value) : {init} {{ throw {delta}; }}
  ~Owner() noexcept(false) {{ last.n = 100; }}
}};
int main() {{
  int n = {start};
  try {{ Owner owner(n); }}
  catch (int code) {{ if (code != {delta}) return 255; return n; }}
  return 254;
}}"
    );
    (source, expected)
}
