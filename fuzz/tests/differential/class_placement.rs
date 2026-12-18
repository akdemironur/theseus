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

// [dcl.init.ref]/2,5, [expr.cond]/1,5 and [basic.life]/7–9. A reference
// selects an owner once. Only that owner's original scope owes cleanup.
// Keep these shapes separate so the direct-target replay stream is stable.
pub const REFERENCE_SHAPES: u8 = 12;

pub fn reference(kind: u8, a: u8, k: u8, explicit: bool) -> (String, u8) {
    let old = if explicit { k + 1 } else { 0 };
    let new = k + 10;
    let guard = k + 20;
    let end = if explicit { "r.~X(); " } else { "" };
    let direct = if explicit { "x.~X(); " } else { "" };
    let decl = format!("X x{{&n, {old}}}; X& r = x;");
    let block = |body: &str| format!("{{ {decl} {body} }}");
    let done = 2 * old + new;
    // Only the selected object's old tag can be zero. The other object
    // always appends its own event. y leaves first, independently of which
    // object was reconstructed and which reference selected it.
    let left = a.is_multiple_of(2);
    let (x, y, pair) = if left {
        (old, guard, 4 * old + 2 * guard + new)
    } else {
        (guard, old, 4 * old + 2 * new + guard)
    };
    let owners = format!("X x{{&n, {x}}}; X y{{&n, {y}}}; bool left = {left};");
    let (record, body, score) = match kind {
        0 => (
            ORDINARY,
            block(&format!(
                "X* p = &x; {end}X* q = ::new (&r) X{{&n, {new}}};
    if (p != q) return 255;
    ++x.tag;"
            )),
            done + 1,
        ),
        1 => (
            ORDINARY,
            block(&format!(
                "X& s = r; int* field = &s.tag;
    {direct}::new (&s) X(&n, {new}); *field += 2;"
            )),
            done + 2,
        ),
        2 => (
            ORDINARY,
            block(&format!(
                "{direct}::new (&r) X{{&n, {new}}};
    r.~X(); ::new (&x) X(&n, {guard}); r.tag += 3;"
            )),
            2 * done + guard + 3,
        ),
        // The reference scope can end before the owning scope, and an
        // intervening object still has its original position at cleanup.
        3 => (
            ORDINARY,
            block(&format!(
                "X y{{&n, {guard}}};
    {{ X& s = r; {end}::new (&s) X(&n, {new}); }}
    if (n != {old}) return 255;"
            )),
            4 * old + 2 * guard + new,
        ),
        4 => (
            ORDINARY,
            block(&format!(
                "{{ X x{{&n, {new}}}; X& s = r; {end}::new (&s) X(&n, x.tag + 1); }}"
            )),
            4 * old + 3 * new + 1,
        ),
        5 => (
            ORDINARY,
            format!(
                "{{ {owners} X& r = left ? x : y; left = !left;
    {end}::new (&r) X(&n, {new}); }}"
            ),
            pair,
        ),
        6 => (
            ORDINARY,
            block(&format!(
                "X y{{&n, {guard}}}; int calls = 0;
    X& s = ++calls == 1 ? r : y;
    {end}::new (&s) X{{&n, {new}}}; ++s.tag;
    if (calls != 1) return 255;"
            )),
            4 * old + 2 * guard + new + 1,
        ),
        7 => (
            ORDINARY,
            format!(
                "{{ {owners} X& u = x; X& v = y;
    X& r = (left ? u : v); X& peer = (left ? v : u);
    {end}::new (&r) X{{&n, peer.tag - 10}}; }}"
            ),
            pair,
        ),
        // Successful repair may name the owner, a surviving reference or a
        // different reference after the failed operation's alias has died.
        8 => (
            ORDINARY,
            block(&format!(
                "{end}try {{ ::new (&r) X(&n, (++n, throw {new}, 0)); }}
    catch (int code) {{ ::new (&x) X(&n, code); }}"
            )),
            done + 2,
        ),
        9 => (
            THROWING,
            block(&format!(
                "try {{ X& s = r; {end}::new (&s) X(&n, -{new}); }}
    catch (int code) {{ ::new (&r) X(&n, code); }}"
            )),
            4 * old + 2 + new,
        ),
        10 => (
            THROWING,
            format!(
                "try {{ {decl} {direct}try {{ ::new (&x) X(&n, -{new}); }}
    catch (int code) {{ ::new (&r) X(&n, code); throw; }}
  }} catch (int) {{}}"
            ),
            4 * old + 2 + new,
        ),
        // The inner placement replaces a distinct object. Its result
        // supplies the outer tag before either implicit destructor runs.
        11 => (
            ORDINARY,
            block(&format!(
                "X y{{&n, 0}}; X& s = y; {end}
    ::new (&r) X{{&n, (::new (&s) X{{&n, {new}}})->tag + 1}};"
            )),
            4 * old + 3 * new + 1,
        ),
        _ => unreachable!(),
    };
    (program(record, &body, a), score + a)
}

pub fn reference_invalid() -> Vec<(String, &'static str)> {
    let access = "object outside its lifetime";
    let destroy = "destruction outside its lifetime";
    [
        ("r.~X(); return x.tag;", access),
        ("int* p = &x.tag; X& s = r; s.~X(); return *p;", access),
        ("::new (&r) X(&n, x.tag);", access),
        ("X& s = r; ::new (&r) X(&n, s.tag);", access),
        (
            "X y{&n, 1}; X& s = false ? r : y; s.~X(); return y.tag;",
            access,
        ),
        (
            "try { ::new (&r) X(&n, -7); } catch (int) { return x.tag; }",
            access,
        ),
        ("r.~X(); x.~X();", destroy),
        ("x.~X(); r.~X();", destroy),
        ("{ X& s = r; s.~X(); }", destroy),
        (
            "try { X& s = r; ::new (&s) X(&n, (throw 7, 0)); } catch (int) {}",
            destroy,
        ),
    ]
    .into_iter()
    .map(|(body, msg)| {
        (
            program(
                THROWING,
                &format!("{{ X x{{&n, 0}}; X& r = x; {body} }}"),
                0,
            ),
            msg,
        )
    })
    .collect()
}
