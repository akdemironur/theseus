// N4861 [class.union]/6, [dcl.init.aggr]/5 and [expr.ass]/1,7.
// A simple assignment can start a member's lifetime only after both
// operand value computations. Direct copies between overlapping members
// use identical types. Mixed unions only store independent scalar values.
pub const SHAPES: u8 = 16;

pub fn unions(kind: u8, a: u8, k: u8, toggle: bool) -> (String, u8) {
    let step = k + 1;
    let b = (a + step) % 64;
    let (ty, other) = if toggle {
        ("unsigned int", "int")
    } else {
        ("int", "unsigned int")
    };
    let mixed = format!("union U {{ {ty} x; {other} y; }};");
    let same = format!("union U {{ {ty} x; {ty} y; }};");
    let main = |decl: &str, body: String, expected| {
        (format!("{decl}\nint main() {{\n  {body}\n}}"), expected)
    };
    match kind {
        // Default initialization leaves no active member. The first
        // store can select either one.
        0 => {
            let field = if toggle { "y" } else { "x" };
            main(
                &same,
                format!("U u; u.{field}={a}; return u.{field}+{step};"),
                a + step,
            )
        }
        // With no default member initializer, {} selects the first
        // member and initializes it from an empty initializer list.
        1 => main(&mixed, format!("U u{{}}; return u.x+{a}+{step};"), a + step),
        2 => main(&mixed, format!("U u{{{a}}}; return u.x+{step};"), a + step),
        3 => main(
            &same,
            format!("U u{{.y={a}}}; u.y=u.y+{step}; return u.y;"),
            a + step,
        ),
        // Read the old member on the RHS before selecting a new one.
        4 => main(
            &same,
            format!("U u{{.x={a}}}; u.y=u.x; return u.y+{step};"),
            a + step,
        ),
        5 => main(
            &same,
            format!("U u{{.y={a}}}; u.x=u.y+{step}; u.y=u.x+{step}; return u.y;"),
            a + 2 * step,
        ),
        // Switching back does not restore the first stored value.
        6 => main(
            &mixed,
            format!(
                "U u{{{a}}}; int old=u.x; u.y=old+{step};
  int saved=u.y; u.x=saved+{step}; return u.x;"
            ),
            a + 2 * step,
        ),
        7 => main(
            &mixed,
            format!("U u{{}}; u.y={b}; int saved=u.y; u.x={a}; return u.x+saved;"),
            a + b,
        ),
        // Each union has its own active member. Reading a member of a
        // different object never aliases the assignment target.
        8 => main(
            &mixed,
            format!(
                "U u; U v; u.x={a}; v.y={b};
  u.y=v.y+{step}; v.x=u.y+{step}; return u.y+v.x;"
            ),
            2 * b + 3 * step,
        ),
        9 => main(
            &mixed,
            format!(
                "U u{{.x={a}}}; U v{{.y={b}}}; int old=u.x;
  u.y=v.y+{step}; v.x=old+{step}; return u.y+2*v.x;"
            ),
            2 * a + b + 3 * step,
        ),
        // The outer object stays live while an inner name hides it.
        10 => main(
            &mixed,
            format!(
                "U u{{{a}}};
  {{ U u{{.y={b}}}; if (u.y!={b}) return 255; }}
  return u.x+{step};"
            ),
            a + step,
        ),
        11 => (
            format!(
                "{same}
int turn(int n) {{ U u; u.y=n; u.x=u.y+{step}; return u.x; }}
int main() {{ U u{{.y={a}}}; int n=turn(u.y); return n+u.y; }}"
            ),
            2 * a + step,
        ),
        // If the RHS throws, neither the new lifetime nor the store
        // takes effect. The old active member remains readable.
        12 => (
            format!(
                "{same}
int fail(int n) {{ throw n; }}
int main() {{
  U u{{.x={a}}};
  try {{ u.y=fail(u.x); }} catch (int n) {{ return u.x+n+{step}; }}
  return 255;
}}"
            ),
            2 * a + step,
        ),
        13 => (
            format!(
                "{mixed}
int fail() {{ throw {step}; }}
int main() {{
  U u;
  try {{ u.x=fail(); }} catch (int n) {{ u.y=n+{a}; return u.y; }}
  return 255;
}}"
            ),
            a + step,
        ),
        // A failed initializer abandons only the inner declaration.
        14 => (
            format!(
                "{mixed}
{ty} fail() {{ throw {step}; }}
int main() {{
  U u{{.y={a}}};
  try {{ U v{{.x=fail()}}; return v.x; }} catch (int n) {{ return u.y+n; }}
}}"
            ),
            a + step,
        ),
        // The conditional expression reads only the selected member.
        15 => main(
            &mixed,
            format!(
                "U u; bool left={toggle};
  if (left) u.x={a}; else u.y={b};
  return (left ? u.x : u.y)+{step};"
            ),
            if toggle { a + step } else { b + step },
        ),
        _ => unreachable!(),
    }
}
