// N4861 [basic.life]/1,5–9, [class.dtor]/19, [except.ctor]/2–3,
// [expr.new]/23,25 and CWG 2721. All destinations are complete, mutable
// automatic objects of the same class as their replacements. A skipped
// destructor would have no side effects even under [basic.life]/5 before
// CWG 2523. Every failed placement is repaired before the owner exits.
pub const SHAPES: u8 = 14;

const ORDINARY: &str = "struct X {
  int* out; int tag;
  X(int* p, int t) : out(p), tag(t) {}
  ~X() { if (tag) { *out *= 2; *out += tag; } }
};";

const THROWING: &str = "struct X {
  int* out; int tag;
  X(int* p, int t) : out(p), tag(t) {
    if (t < 0) { tag = -t; *out *= 2; ++*out; throw tag; }
  }
  ~X() { if (tag) { *out *= 2; *out += tag; } }
};";

fn program(record: &str, body: &str, bias: u8) -> String {
    format!(
        "#include <new>
{record}
int main() {{
  int n = 0;
  {body}
  return n + {bias};
}}"
    )
}

// An event of weight w appends n = 2*n + w. Distinct weights detect
// reversed cleanup. At most two failed constructors add a unit event.
// The final bias is at most 63. Reserve 255 for a failed identity check.
pub fn replacement(kind: u8, a: u8, k: u8, explicit: bool) -> (String, u8) {
    let old = if explicit { k + 1 } else { 0 };
    let new = k + 10;
    let guard = k + 20;
    let end = if explicit { "x.~X(); " } else { "" };
    let decl = format!("X x{{&n, {old}}};");
    let place = format!("::new (&x) X(&n, {new})");
    let done = 2 * old + new;
    let block = |body: &str| format!("{{ {decl} {body} }}");
    let (record, body, score) = match kind {
        0 => (ORDINARY, block(&format!("{end}{place};")), done),
        1 => (
            ORDINARY,
            block(&format!(
                "X* p = &x; {end}X* q = ::new (&x) X{{&n, {new}}};
    if (p != q) return 255;
    ++p->tag;"
            )),
            done + 1,
        ),
        2 => (
            ORDINARY,
            block(&format!("X& r = x; {end}{place}; r.tag += 2;")),
            done + 2,
        ),
        // [basic.life]/8. Ordinary corresponding members are themselves
        // transparently replaceable. The old pointer and reference follow.
        3 => (
            ORDINARY,
            block(&format!("int* field = &x.tag; {end}{place}; *field += 3;")),
            done + 3,
        ),
        4 => (
            ORDINARY,
            block(&format!(
                "int& field = x.tag; {end}{place}; ++field;
    x.~X(); ::new (&x) X{{&n, {guard}}}; ++field;"
            )),
            2 * (done + 1) + guard + 1,
        ),
        // The original scope owns the implicit call. Moving x's cleanup
        // to the replacement site would call the two destructors in reverse.
        5 => (
            ORDINARY,
            block(&format!(
                "X y{{&n, {guard}}}; {{ {end}{place}; }}
    if (n != {old}) return 255;"
            )),
            4 * old + 2 * guard + new,
        ),
        6 => (
            ORDINARY,
            format!(
                "try {{ {decl} X y{{&n, {guard}}}; {end}{place}; throw 1; }}
  catch (int) {{}}"
            ),
            4 * old + 2 * guard + new,
        ),
        // The owner outlives the handler. A failed argument does not
        // invoke the constructor. A failed constructor records its own
        // side effect but contributes no complete-object destructor.
        7 => (
            ORDINARY,
            block(&format!(
                "{end}try {{ ::new (&x) X(&n, (throw {new}, 0)); }}
    catch (int code) {{ ::new (&x) X(&n, code); }}"
            )),
            done,
        ),
        8 => (
            THROWING,
            block(&format!(
                "{end}try {{ ::new (&x) X(&n, -{new}); }}
    catch (int code) {{ ::new (&x) X(&n, code); }}"
            )),
            4 * old + 2 + new,
        ),
        9 => (
            THROWING,
            block(&format!(
                "{end}try {{ ::new (&x) X(&n, -{new}); }}
    catch (int code) {{
      try {{ ::new (&x) X(&n, -code); }}
      catch (int again) {{ ::new (&x) X(&n, again); }}
    }}"
            )),
            8 * old + 6 + new,
        ),
        // Reinitializing a reference member must not overwrite its old
        // referent. The two counters have different storage and lifetimes.
        10 => (
            "struct X {
  int& out; int tag;
  X(int& p, int t) : out(p), tag(t) {}
  ~X() { if (tag) { out *= 2; out += tag; } }
};",
            format!(
                "int other = 0;
  {{ X x{{n, {old}}}; {end}::new (&x) X(other, {new}); }}
  if (n != {old}) return 255;
  n += other;"
            ),
            old + new,
        ),
        11 => (
            ORDINARY,
            format!(
                "{{ X x{{&n, {guard}}};
    {}
    if (n != {done}) return 255;
    ++x.tag;
  }}",
                block(&format!("{end}{place};"))
            ),
            2 * done + guard + 1,
        ),
        12 => (
            ORDINARY,
            format!("while (true) {{ {decl} {end}{place}; break; }}"),
            done,
        ),
        // Retry in a nested handler, then leave the owner's scope via
        // rethrow. The outer handler must observe the replacement's cleanup.
        13 => (
            THROWING,
            format!(
                "try {{ {decl} {end}try {{ ::new (&x) X(&n, -{new}); }}
    catch (int code) {{ ::new (&x) X(&n, code); throw; }}
  }} catch (int) {{}}"
            ),
            4 * old + 2 + new,
        ),
        _ => unreachable!(),
    };
    (program(record, &body, a), score + a)
}

// Lean only. Access through a stored member address fails during the
// lifetime gap just as direct member selection does. Entering the caller's
// cleanup without a live successor is a separate violation [basic.life]/9.
pub fn invalid() -> Vec<(String, &'static str)> {
    let access = "object outside its lifetime";
    let destroy = "destruction outside its lifetime";
    [
        ("x.~X(); return x.tag;", access),
        ("int* p = &x.tag; x.~X(); return *p;", access),
        ("int& r = x.tag; x.~X(); r = 2;", access),
        ("::new (&x) X(&n, x.tag);", access),
        ("int* p = &x.tag; ::new (&x) X(&n, *p);", access),
        (
            "try { ::new (&x) X(&n, (throw 7, 0)); } catch (int) { return x.tag; }",
            access,
        ),
        (
            "try { ::new (&x) X(&n, -7); } catch (int) { return x.tag; }",
            access,
        ),
        ("x.~X(); x.~X();", destroy),
        ("x.~X();", destroy),
        (
            "try { ::new (&x) X(&n, (throw 7, 0)); } catch (int) {}",
            destroy,
        ),
        ("try { ::new (&x) X(&n, -7); } catch (int) {}", destroy),
    ]
    .into_iter()
    .map(|(body, msg)| {
        (
            program(THROWING, &format!("{{ X x{{&n, 0}}; {body} }}"), 0),
            msg,
        )
    })
    .chain([(
        program(
            THROWING,
            "try { X x{&n, 0}; x.~X(); throw 7; } catch (int) {}",
            0,
        ),
        destroy,
    )])
    .collect()
}
