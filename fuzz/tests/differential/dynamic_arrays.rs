// N4861 [expr.new]/9,22–25, [dcl.init]/17.5 (CWG 2708), [dcl.init.aggr],
// [except.ctor] and [expr.delete]. The runtime bound counts complete rows.
// All valid allocations are small. There is no read from an empty array.
pub const SHAPES: u8 = 19;
const NEXT: &str = "int next(int& i) { return i++; }";
const TAG: &str = "struct J { int* p; int id; ~J() { *p *= 2; *p += id; } };";

pub fn dynamic_arrays(kind: u8, a: u8, k: u8, parens: bool) -> (String, u8) {
    let x = k + 1;
    let y = x + 10;
    let z = x + 20;
    let count = 2 + k % 3;
    let reverse = 2 * y + x;
    let init = |items: &str| {
        if parens {
            format!("({items})")
        } else {
            format!("{{{items}}}")
        }
    };
    let run = |decl: &str, n: u8, body: String, expected: u8| {
        (
            format!("{decl}\nint main() {{\n  int n={n};\n  {body}\n}}"),
            expected,
        )
    };
    // Check the prefix, then the last element when a suffix exists.
    // All successful allocations have a matching delete[].
    let array = |decl: &str, ty: &str, items: &str, observe: &str, expected: u8| {
        let list = init(items);
        run(
            decl,
            count,
            format!(
                "auto v=new {ty}{list};
  int r={observe};
  delete[] v;
  return r;"
            ),
            expected,
        )
    };
    match kind {
        0 => array(
            "",
            "int[n]",
            &format!("{a},{x}"),
            "v[0]+v[1]+(n>2 ? v[n-1] : 0)",
            a + x,
        ),
        // The bound expression runs once and precedes the initializer.
        1 => {
            let list = init(&format!("n,{a}"));
            run(
                "",
                count - 1,
                format!(
                    "auto v=new int[++n]{list};
  int r=v[0]+v[1];
  delete[] v;
  return n=={count} ? r : 255;"
                ),
                count + a,
            )
        }
        // Initializer side effects are sequenced across the explicit prefix.
        2 => {
            let list = init("next(i),next(i)");
            run(
                NEXT,
                count,
                format!(
                    "int i={a}; auto v=new int[n]{list};
  int r=v[0]=={a} && i=={} ? v[1]+{x} : 255;
  delete[] v;
  return r;",
                    a + 2
                ),
                a + 1 + x,
            )
        }
        3 => {
            let list = init("&i,&j");
            run(
                "",
                count,
                format!(
                    "int i={a}; int j={x}; auto v=new int*[n]{list};
  *v[0]+=*v[1];
  bool ok=n==2 || v[n-1]==nullptr;
  delete[] v;
  return ok ? i : 255;"
                ),
                a + x,
            )
        }
        4 => {
            let list = init("");
            run(
                "",
                0,
                format!("auto v=new int[n]{list}; delete[] v; return {};", a + x),
                a + x,
            )
        }
        5 => array(
            "",
            "int[n][2]",
            &format!("{{{a},{x}}},{{{y}}}"),
            "v[0][0]+v[0][1]+v[1][0]+v[1][1]+(n>2 ? v[n-1][1] : 0)",
            a + x + y,
        ),
        6 => {
            let list = init("{next(i),next(i)},{next(i)}");
            run(
                NEXT,
                count,
                format!(
                    "int i={a}; auto v=new int[n][2]{list};
  int r=v[0][1]=={} && v[1][0]=={} ? v[0][0]+v[1][1]+{x} : 255;
  delete[] v;
  return r;",
                    a + 1,
                    a + 2
                ),
                a + x,
            )
        }
        7 => array(
            &format!("struct E {{ int x={x}; }};"),
            "E[n]",
            &format!("E{{{a}}},E{{{y}}}"),
            "v[0].x+v[1].x+(n>2 ? v[n-1].x : 0)",
            a + y + if count > 2 { x } else { 0 },
        ),
        8 => array(
            &format!("struct E {{ int x; E() : x({x}) {{}} E(int i) : x(i) {{}} }};"),
            "E[n]",
            &format!("E({a}),E({y})"),
            "v[0].x+v[1].x+(n>2 ? v[n-1].x : 0)",
            a + y + if count > 2 { x } else { 0 },
        ),
        // All explicitly initialized elements record their destruction.
        // A default-constructed element has no pointer into the log.
        9 | 10 | 13..=17 => {
            let throwing_default = kind == 14 || kind == 16;
            let default_body = if throwing_default { "throw 7;" } else { "" };
            let decl = format!(
                "struct D {{
  int* p; int id;
  D() : p(nullptr), id(0) {{ {default_body} }}
  D(int* q,int i) : p(q), id(i) {{ if (i==30) throw 7; }}
  ~D() {{ if (p) {{ *p *= 2; *p += id; }} }}
}};"
            );
            let pair = format!("D(&log,{x}),D(&log,{y})");
            let (ty, items) = match kind {
                9 | 14 => ("D[n]", pair),
                10 | 16 => ("D[n][2]", format!("{{{pair}}}")),
                13 => ("D[n]", format!("{pair},D(&log,30)")),
                15 => ("D[n][2]", format!("{{{pair}}},{{D(&log,30)}}")),
                17 => ("D[n][2]", format!("{{{pair}}},{{D(&log,{z}),D(&log,30)}}")),
                _ => unreachable!(),
            };
            let list = init(&items);
            let allocate = format!("auto v=new {ty}{list};");
            let body = if kind < 13 {
                format!(
                    "{allocate}
  bool ok=log==0;
  delete[] v;
  if (!ok) return 255;"
                )
            } else {
                // Unwind only completed objects. The final shape includes
                // the first element of a partially constructed second row.
                format!(
                    "try {{ {allocate} delete[] v; return 255; }}
  catch (int i) {{ if (i!=7) return 255; }}"
                )
            };
            let n = if kind >= 13 { count + 1 } else { count };
            run(
                &decl,
                n,
                format!(
                    "int log=0;
  {body}
  return log+{a};"
                ),
                reverse + a + if kind == 17 { 4 * z } else { 0 },
            )
        }
        // Temporaries in the initializer survive through the whole
        // new-expression. The second call can also exit by exception.
        11 | 12 => {
            let stop = if kind == 12 {
                "if (j.id>10) throw 7;"
            } else {
                ""
            };
            let decl = format!("{TAG}\nint read(const J& j) {{ {stop} return j.id; }}");
            let list = init(&format!("read(J{{&log,{x}}}),read(J{{&log,{y}}})"));
            let body = if kind == 11 {
                format!(
                    "auto v=new int[n]{list};
  bool ok=v[0]=={x} && v[1]=={y};
  delete[] v;
  if (!ok) return 255;"
                )
            } else {
                format!(
                    "try {{ auto v=new int[n]{list}; delete[] v; return 255; }}
  catch (int i) {{ if (i!=7) return 255; }}"
                )
            };
            run(
                &decl,
                count,
                format!(
                    "int log=0;
  {body}
  return log+{a};"
                ),
                reverse + a,
            )
        }
        // Clang can omit the row filler for a braced, constant zero bound.
        // Neither that form nor the runtime control constructs a leaf.
        18 => {
            let bound = if a.is_multiple_of(2) { "0" } else { "n" };
            let rows = ["[2]", "[2][3]", "[2][3][1]"][usize::from(k % 3)];
            let list = init("");
            run(
                "struct E { E() { throw 7; } };",
                0,
                format!(
                    "try {{ auto v=new E[{bound}]{rows}{list}; delete[] v; }}
  catch (int) {{ return 255; }}
  return {a}+{x};"
                ),
                a + x,
            )
        }
        _ => unreachable!(),
    }
}
