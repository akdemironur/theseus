// N4861 [basic.life]/5–9, [class.base.init]/13, [class.dtor]/14–15,
// [except.ctor]/2–3. All replacements are complete mutable X objects.
// The old object either receives an explicit call or has only zero tags,
// so skipping its destructor has no effects even before CWG 2523.
pub const SHAPES: u8 = 12;

const LEAF: &str = "struct E {
  int& log; int tag;
  E(int& n, int v, int fail) : log(n), tag(v) {
    if (fail) { n *= 10; n += fail; throw fail; }
  }
  ~E() { if (tag) { log *= 10; log += tag; } }
};";

// The spelling of the mem-initializers is intentionally reversed.
// A nonzero a, b or c throws in first, last or the owner body. Braces
// sequence the arguments so the search focuses on lifetime transitions.
fn pair(implicit: bool) -> String {
    let dtor = if implicit {
        ""
    } else {
        "  ~X() { if (first.tag) { first.log *= 10; ++first.log; } }"
    };
    format!(
        "struct X {{
  E first; E last;
  X(int& n, int v, int a, int b, int c)
      : last{{n, v ? 2 : 0, b}}, first{{n, v, a}} {{
    if (c) {{ n *= 10; n += c; throw c; }}
  }}
{dtor}
}};"
    )
}

const DEEP: &str = "struct Mid {
  E leaf;
  Mid(int& n, int v, int fail) : leaf{n, v, 0} {
    if (fail) { n *= 10; n += fail; throw fail; }
  }
  ~Mid() { if (leaf.tag) { leaf.log *= 10; leaf.log += 2; } }
};
struct X {
  Mid mid;
  X(int& n, int v, int fail) : mid{n, v, fail} {}
  ~X() { if (mid.leaf.tag) { mid.leaf.log *= 10; ++mid.leaf.log; } }
};";

fn program(record: &str, body: &str, bias: u8) -> String {
    format!(
        "#include <new>
{LEAF}
{record}
int main() {{
  int n = 0;
  {body}
  if (n > 129) return 255;
  return n + {bias};
}}"
    )
}

// A complete destruction writes the digits 1 (owner body, if any),
// 2 (last member or Mid body), then the tag of first or Mid::leaf.
// Check old destruction and failed construction separately before reading
// the final trace. Its maximum is 129, plus at most 63 for the bias.
pub fn replacement(kind: u8, a: u8, k: u8, explicit: bool) -> (String, u8) {
    let implicit = matches!(kind, 1 | 6 | 8);
    let deep = matches!(kind, 2 | 3 | 10);
    let record = if deep {
        DEEP.to_owned()
    } else {
        pair(implicit)
    };
    let old = if explicit { 9 } else { 0 };
    let end = if explicit { "r.~X(); " } else { "" };
    let tag = 3 + k % 6;
    let base = if implicit { 20 } else { 120 };
    let before = if explicit { base + old } else { 0 };
    let done = base + tag;
    let ok = if deep { "0" } else { "0, 0, 0" };
    let decl = format!("X x{{n, {old}, {ok}}}; X& r = x;");
    let gap = format!("{end}seen = n; n = 0;");
    let place = format!("::new (&r) X{{n, {tag}, {ok}}}");
    let block = |body: &str| format!("{{ {decl} {body} }}");
    let (body, score) = match kind {
        0 => (
            block(&format!(
                "{gap} X* p = ::new (&x) X{{n, {tag}, {ok}}}; ++p->first.tag;"
            )),
            done + 1,
        ),
        // Ordinary corresponding subobjects follow their containing
        // objects recursively. Check identity as well as the stored values.
        1 => (
            block(&format!(
                "E& e = x.first; E* p = &x.last; {gap} {place};
    if (&e != &r.first || p != &r.last) return 255;
    ++e.tag; p->tag += 2;"
            )),
            done + 21,
        ),
        2 => (
            block(&format!(
                "Mid& m = r.mid; E* p = &m.leaf;
    int& v = p->tag; int* slot = &x.mid.leaf.tag;
    {gap} {place};
    if (&m != &x.mid || p != &x.mid.leaf || slot != &r.mid.leaf.tag) return 255;
    ++v; if (*slot != {tag} + 1 || p->tag != *slot) return 255;"
            )),
            done + 1,
        ),
        // The reference inside E now binds n. A reference obtained from
        // the old E::log still denotes the original independent counter.
        3 => (
            format!(
                "int other = 0;
  {{ X x{{other, {old}, {ok}}}; X& r = x;
    E& e = x.mid.leaf; int& original = e.log;
    {end}seen = other; {place};
    ++original; if (&e.log != &n || other != seen + 1) return 255;
  }}"
            ),
            done,
        ),
        4 => (
            block(&format!(
                "int* p = &r.first.tag; {gap} {place}; ++*p;
    x.~X(); int middle = n; n = 0; ::new (&x) X{{n, {tag}, {ok}}};
    if (middle != {done} + 1 || *p != {tag}) return 255;"
            )),
            done,
        ),
        // A later local still precedes the original owner's destruction.
        5 => (
            format!(
                "{}
  if (n != 4000 + {done}) return 255;
  n -= 4000;",
                block(&format!("E guard{{n, 4, 0}}; {{ {gap} {place}; }}"))
            ),
            done,
        ),
        6 => (
            format!("try {{ {decl} {gap} {place}; throw 1; }} catch (int) {{}}"),
            done,
        ),
        // Record exactly which completed subobjects were unwound. No
        // complete X destructor runs for the failed attempt. Repair before
        // exiting the owner, including on the rethrow path.
        7..=11 => {
            let (arg, code, failed) = match kind {
                7 => ("4, 0, 0", 4, 4),                 // first fails
                8 => ("0, 5, 0", 5, 59),                // last fails, first unwinds
                9 => ("0, 0, 6", 6, 629),               // X fails, last then first unwind
                10 => ("7", 7, 79),                     // Mid fails, leaf unwinds
                _ => ("(++n, throw 8, 0), 0, 0", 8, 1), // no subobjects started
            };
            let field = if deep { "mid.leaf" } else { "first" };
            let rethrow = if kind == 9 { " throw;" } else { "" };
            let body = block(&format!(
                "X* owner = &x; E* member = &x.{field}; int* slot = &member->tag;
    {gap} try {{ ::new (&r) X{{n, 9, {arg}}}; return 255; }}
    catch (int code) {{
      int trace = n; n = 0;
      X* p = ::new (&x) X{{n, {tag}, {ok}}};
      if (code != {code} || trace != {failed}) return 255;
      if (owner != p || member != &p->{field} || slot != &p->{field}.tag) return 255;
      ++*slot;{rethrow}
    }}"
            ));
            let body = if kind == 9 {
                format!("try {body} catch (int) {{}}")
            } else {
                body
            };
            (body, done + 1)
        }
        _ => unreachable!(),
    };
    let body = format!("int seen = 0;\n  {body}\n  if (seen != {before}) return 255;");
    (program(&record, &body, a), score + a)
}

// Lean only. Neither a surviving address nor a partially initialized
// replacement permits access to a retired member or discharges the
// original scope's nontrivial destruction obligation.
pub fn invalid() -> Vec<(String, &'static str)> {
    let access = "object outside its lifetime";
    let destroy = "destruction outside its lifetime";
    let implicit = pair(true);
    let explicit = pair(false);
    let cases = [
        (&implicit[..], "r.~X(); return x.first.tag;", access),
        (&explicit, "E* p = &r.last; x.~X(); return p->tag;", access),
        (DEEP, "int& v = x.mid.leaf.tag; r.~X(); ++v;", access),
        (
            DEEP,
            "int* p = &x.mid.leaf.tag; ::new (&r) X{n, *p, 0};",
            access,
        ),
        (
            &explicit,
            "E& e = x.first; ::new (&r) X{n, e.tag, 0, 0, 0};",
            access,
        ),
        (
            &implicit,
            "E* p = &x.first; try { ::new (&r) X{n, 9, 0, 5, 0}; } catch (int) { return p->tag; }",
            access,
        ),
        (
            DEEP,
            "int* p = &r.mid.leaf.tag; try { ::new (&r) X{n, 9, 7}; } catch (int) { return *p; }",
            access,
        ),
        (&implicit, "r.~X(); x.~X();", destroy),
        (&implicit, "x.~X();", destroy),
        (
            &implicit,
            "try { ::new (&r) X{n, 9, 4, 0, 0}; } catch (int) {}",
            destroy,
        ),
        (
            &explicit,
            "try { ::new (&r) X{n, 9, 0, 0, 6}; } catch (int) {}",
            destroy,
        ),
        (
            DEEP,
            "try { ::new (&r) X{n, 9, 7}; } catch (int) {}",
            destroy,
        ),
    ];
    cases
        .into_iter()
        .map(|(record, body, msg)| {
            let ok = if record == DEEP { "0" } else { "0, 0, 0" };
            (
                program(
                    record,
                    &format!("{{ X x{{n, 0, {ok}}}; X& r = x; {body} }}"),
                    0,
                ),
                msg,
            )
        })
        .collect()
}
