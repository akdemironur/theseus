// N4861 [basic.life]/8, [expr.call]/8, [dcl.init.list]/4. Each of two
// distinct trees is replaced twice. All destructors are trivial.
pub const CASES: u8 = 8;

pub fn replacement(bits: u8) -> (String, Vec<u8>) {
    assert!(bits < CASES);
    let (x, y) = if bits < 4 { (4, 2) } else { (1, 7) };
    let step = bits & 1;
    let braced = bits & 2 != 0;
    let (open, close) = if braced { ("{", "}") } else { ("(", ")") };
    let delta = if step == 0 { "" } else { " + 1" };
    let control = 10 * x + y;
    let source = format!(
        "#include <new>
struct Leaf {{ int n; Leaf(int v) : n(v) {{}} }};
struct Mid {{ Leaf leaf; Mid(int v) : leaf{{v}} {{}} }};
struct X {{ Mid mid; X(int v) : mid{{v}} {{}} }};
struct Pair {{
  int value;
  Pair(X* a, X* b) : value(a->mid.leaf.n) {{
    value *= 10;
    value += b->mid.leaf.n;
  }}
}};
int main() {{
  X x{{0}}; X y{{0}}; X& a = x; X& b = y;
  int& left = x.mid.leaf.n; int* right = &y.mid.leaf.n;
  Pair p(::new (&a) X{{{x}}}, ::new (&b) X{{{y}}});
  if (p.value != {control}) return 255;
  Pair q{open}::new (&a) X{{*right{delta}}}, ::new (&b) X{{left{delta}}}{close};
  return q.value;
}}"
    );
    // The old aliases follow the corresponding leaf scalars. Left first
    // yields (y+d,y+2d), right first (x+2d,x+d). For d=0 the seeds
    // differ. For d=1 the scores differ modulo 11. Both fit in 0..=89.
    let mut scores = vec![11 * y + 12 * step];
    if !braced {
        scores.push(11 * x + 21 * step);
    }
    (source, scores)
}
