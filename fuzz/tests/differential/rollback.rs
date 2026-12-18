// N4861 [dcl.init.aggr]/6, [except.ctor]/2–3 and [class.temporary]/6.
// R writes only through q, independently of the lifetime of its referent.
// Both destructors append a digit to a counter that outlives the array.
fn program(base: u8, body: &str) -> String {
    format!(
        "struct D {{ int* p; int id; ~D() {{ *p *= {base}; *p += id; }} }};
struct R {{ const D& d; int* q; int id; ~R() {{ *q *= {base}; *q += id; }} }};
const D& bad() {{ throw 1; }}
int* fail() {{ throw 1; }}
const D& pass(const D& d) {{ return d; }}
int main() {{
  int n=0;
  {body}
  return n;
}}"
    )
}

pub fn controls() -> [(&'static str, String, u8); 3] {
    [
        (
            "ordinary call argument",
            program(
                10,
                "try { R a[2]{{pass(D{&n,2}),&n,4},{bad(),&n,0}}; return 255; }
  catch (int) {}",
            ),
            24,
        ),
        (
            "first element fails",
            program(
                10,
                "try { R a[1]{{D{&n,2},fail(),4}}; return 255; }
  catch (int) {}",
            ),
            2,
        ),
        (
            "existing referent",
            program(
                10,
                "{
    D live{&n,2};
    try { R a[2]{{live,&n,4},{bad(),&n,0}}; return 255; }
    catch (int) { if (n!=4) return 255; }
  }",
            ),
            42,
        ),
    ]
}

// The digit sequence is the oracle. Count a pending temporary before
// unwinding the completed prefix. Completed R elements unwind in reverse
// order, followed by their extended D temporaries in reverse order.
pub fn lean_only() -> Vec<(String, u8)> {
    let mut cases = Vec::new();
    for by_ref in [false, true] {
        let mut add = |dims: &str, items: String, throws: bool, base: u8, digits: &[u8]| {
            let name = if by_ref { "const R (&a)" } else { "R a" };
            let decl = format!("{name}{dims}={{{items}}};");
            let body = if throws {
                format!("try {{ {decl} return 255; }} catch (int) {{}}")
            } else {
                format!("{{ {decl} if (n!=0) return 255; }}")
            };
            let expected = digits.iter().fold(0u8, |n, d| base * n + d);
            cases.push((program(base, &body), expected));
        };
        let bad = "{bad(),&n,0}";
        for (r, d) in [(4, 2), (7, 5)] {
            let first = format!("{{D{{&n,{d}}},&n,{r}}}");
            add("[1]", first.clone(), false, 10, &[r, d]);
            add("[2]", format!("{first},{bad}"), true, 10, &[r, d]);
            add("[1][2]", format!("{{{first},{bad}}}"), true, 10, &[r, d]);
            add(
                "[2][1]",
                format!("{{{first}}},{{{bad}}}"),
                true,
                10,
                &[r, d],
            );
        }
        // Four base-four digits fit in the process exit code. The second
        // set also distinguishes the two element destructors.
        for (r, s, d, e) in [(2, 2, 1, 3), (1, 3, 3, 2)] {
            let first = format!("{{D{{&n,{d}}},&n,{r}}}");
            let second = format!("{{D{{&n,{e}}},&n,{s}}}");
            let pending = format!("{{D{{&n,{e}}},fail(),{s}}}");
            add("[2]", format!("{first},{pending}"), true, 4, &[e, r, d]);
            add(
                "[3]",
                format!("{first},{second},{bad}"),
                true,
                4,
                &[s, r, e, d],
            );
            add("[2]", format!("{first},{second}"), false, 4, &[s, r, e, d]);
        }
    }
    cases
}
