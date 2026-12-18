// Different instantiations sometimes have the same parameter types after
// substitution. Addressing them by their source name would be ambiguous.
pub const TEMPLATES: u8 = 12;

pub fn specialization(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 | 1 => {
            let refmark = if kind == 1 { "&" } else { "" };
            let increment = k + 1;
            (
                format!(
                    "template<class T> int bump(T{refmark} x) {{ x += {increment}; return x; }}
int main() {{ int v={a}; int y=bump(v); return v+y; }}"
                ),
                2 * a + if kind == 1 { 2 * increment } else { increment },
            )
        }
        2 => (
            format!(
                "template<class T> int inc(T x) {{ return ++x; }}
int main() {{ int n={a}; int x=inc<int>(n); int y=inc<int&>(n); return x+y+n; }}"
            ),
            3 * (a + 1),
        ),
        3 => (
            format!(
                "template<class T> int below_zero(T x) {{ return x<0; }}
int main() {{
  int x=-{a}-1; unsigned int y=x;
  return 10*below_zero(x)+below_zero(y);
}}"
            ),
            10,
        ),
        4 => (
            format!(
                "template<class T> int score(const T& x) {{ return x+1; }}
template<> int score<unsigned int>(const unsigned int& x) {{ return x+3; }}
int main() {{ int x={a}; unsigned int y={k}; return score(x)+score(y); }}"
            ),
            a + k + 4,
        ),
        5 => (
            format!(
                "template<class T> int value(const T& x) {{ return x + {k}; }}
int main() {{ int v={a}; int first=value(v); ++v; return first+value(v); }}"
            ),
            2 * (a + k) + 1,
        ),
        6 => (
            format!(
                "template<class T> T& first(T* p) {{ return *p; }}
int main() {{ int data[2]={{{a},{k}}}; first(data) += data[1]; return data[0]; }}"
            ),
            a + k,
        ),
        7 => (
            format!(
                "template<class T> int step(T& x,int n) {{
  if (!n) return x;
  ++x; return step(x,n-1);
}}
int main() {{ int x={a}; int y=step(x,{k}); return x+y; }}"
            ),
            2 * (a + k),
        ),
        8 => (
            format!(
                "template<class T> int score(T x) {{ return x+1; }}
template<class T> int score(T* x) {{ return *x+2; }}
int main() {{ int x={a}; return score(x)+score(&x); }}"
            ),
            2 * a + 3,
        ),
        9 => (
            format!(
                "template<class T> T add(T x,T y) {{ return x+y; }}
template<class T> int twice(T x) {{ return add(x,x); }}
int main() {{ unsigned int n={a}; return twice(n)+add({k},1); }}"
            ),
            2 * a + k + 1,
        ),
        10 => (
            format!(
                "template<class T> int f(T x) {{ return x+1; }}
int f(int x) {{ return x+3; }}
int main() {{ return f({a})+f<int>({k})+f({flag}); }}"
            ),
            a + k + 5 + u8::from(flag),
        ),
        11 => (
            format!(
                "struct Box {{ int x; Box(int n): x(n) {{}} }};
template<class T> int bump(T& obj) {{ return ++obj.x; }}
int main() {{ Box b({a}); int y=bump(b); return y+b.x; }}"
            ),
            2 * (a + 1),
        ),
        _ => unreachable!(),
    }
}

pub fn invalid_specializations() -> Vec<(String, &'static str)> {
    vec![
        ("template<class T> T get(T* p) { return *p; } int main() { int* p=nullptr; return get(p); }".into(),"null pointer"),
        ("template<class T> T& ref(T& x) { return x; } int main() { int* p=nullptr; { int n=4; p=&ref(n); } return *p; }".into(),"object outside its lifetime"),
    ]
}

pub const FLOATS: u8 = 12;

// The exit code checks the whole representation. No NaN payload, sign of NaN,
// or process-dependent pointer value contributes to an exact comparison.
fn binary32(body: &str, expected: f32) -> (String, u8) {
    let bits = expected.to_bits();
    (
        format!(
            "int main() {{ {body}
  return __builtin_bit_cast(unsigned int, result) == {bits}u ? 0 : 255;
}}"
        ),
        0,
    )
}

fn binary64(body: &str, expected: f64) -> (String, u8) {
    let bits = expected.to_bits();
    (
        format!(
            "int main() {{ {body}
  return __builtin_bit_cast(unsigned long, result) == {bits}ul ? 0 : 255;
}}"
        ),
        0,
    )
}

pub fn floating(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 => binary32(
            &format!("float x={a}.25f; float result=x/{}.0f;", k + 3),
            (f32::from(a) + 0.25) / f32::from(k + 3),
        ),
        1 => binary64(
            &format!("double x={a}.125; double result=x/{}.0;", k + 3),
            (f64::from(a) + 0.125) / f64::from(k + 3),
        ),
        2 => {
            let n = 16_777_216 + 2 * u32::from(a) + 1;
            binary32(&format!("unsigned int i={n}u; float result=i;"), n as f32)
        }
        3 => {
            // Two adjacent midpoints round in opposite directions. Exercise
            // both even if only one draw of this shape occurs at a given seed.
            let up = (1.0 + 2.0 * f64::from(f32::EPSILON)).to_bits();
            (
                format!(
                    "int main() {{
  double low=1.000000059604644775390625;
  double high=1.000000178813934326171875;
  float x=low; float y=high; double back=y;
  if (x!=1.0f || __builtin_bit_cast(unsigned long,back)!={up}ul) return 255;
  return {a};
}}"
                ),
                a,
            )
        }
        4 => {
            // Each exact odd square is one above the nearest even binary32
            // product. A fused operation would return one instead of zero.
            let x = 4097 + 2 * u32::from(k);
            let rounded = x * x - 1;
            binary32(
                &format!("float x={x}.0f; float result=x*x-{rounded}.0f;"),
                0.0,
            )
        }
        5 => (
            format!(
                "int main() {{
  float x=-0.0f; double y=x; float z=-x;
  if (x || y || x!=z) return 255;
  if (__builtin_bit_cast(unsigned int,x)!=2147483648u) return 254;
  if (__builtin_bit_cast(unsigned long,y)!=9223372036854775808ul) return 253;
  if (__builtin_bit_cast(unsigned int,z)!=0u) return 252;
  return {a};
}}"
            ),
            a,
        ),
        6 => (
            format!(
                "int main() {{
  float x=__builtin_bit_cast(float,0x7fc00001u);
  double y=__builtin_bit_cast(double,0x7ff8000000000001ul);
  if (x==x || !(x!=x) || x<=x || x>=x || x<0 || x>0 || !x) return 255;
  if (y==y || !(y!=y) || y<=y || y>=y || y<0 || y>0 || !y) return 254;
  return {a};
}}"
            ),
            a,
        ),
        7 => (
            format!(
                "int main() {{
  double x=-{a}.75; float y={k}.5f; int i=x; unsigned int j=y;
  return 100+i+j;
}}"
            ),
            100 - a + k,
        ),
        8 => (
            format!(
                "void add(double& x, float delta) {{ x += delta; }}
int main() {{ double x={a}.25; add(x, {k}.5f); return static_cast<int>(x*2.0); }}"
            ),
            2 * (a + k) + 1,
        ),
        9 => {
            let bits = u32::from(a) + 1;
            binary32(
                &format!("float x=__builtin_bit_cast(float,{bits}u); float result=x*2.0f;"),
                f32::from_bits(bits * 2),
            )
        }
        10 => (
            format!(
                "int main() {{
  bool b={flag}; double x=b; double y={k}.25;
  if (b && !(x>0.0)) return 255;
  return x<y ? {a} : {k};
}}"
            ),
            if !flag || k > 0 { a } else { k },
        ),
        11 => {
            let mut expected = f64::from(a);
            for _ in 0..k {
                expected += 0.1;
            }
            binary64(
                &format!("double result={a}.0; for(int i=0;i<{k};++i) result+=0.1;"),
                expected,
            )
        }
        _ => unreachable!(),
    }
}

pub fn invalid_floating() -> Vec<(String, &'static str)> {
    let range = "floating to integral conversion out of range";
    let zero = "floating division by zero";
    vec![
        (
            "int main() { double x=2147483648.0; return static_cast<int>(x); }".into(),
            range,
        ),
        (
            "int main() { float x=-1.5f; unsigned int n=x; return n; }".into(),
            range,
        ),
        ("int main() { float x=0.0f; return 1.0f/x; }".into(), zero),
        ("int main() { double x=-0.0; return 1.0/x; }".into(), zero),
    ]
}

pub const CONSTANTS: u8 = 12;

pub fn constant(kind: u8, a: u8, k: u8, flag: bool) -> (String, u8) {
    match kind {
        0 => (format!("constexpr int f(int x) {{
  if (__builtin_is_constant_evaluated()) return x+1;
  return x+2;
}}
int main() {{ constexpr int c=f({a}); int r=f({k}); return c+2*r; }}"), a+1+2*(k+2)),
        1 => (format!("constexpr int phase() {{ return __builtin_is_constant_evaluated() ? 1 : 3; }}
constexpr int g(int x) {{ return x+phase(); }}
int main() {{ constexpr int x=g({a}); int y=g(x); return x+y; }}"), 2*a+5),
        2 => (format!("constexpr int sum(int n) {{
  int s=0; for(int i=1;i<=n;++i) s+=i; return s;
}}
int main() {{ constexpr int s=sum({k}); return {a}+s; }}"), a+k*(k+1)/2),
        3 => (format!("constexpr int inc(int n,int k) {{ if (!k) return n; return inc(n+1,k-1); }}
int main() {{ constexpr int v=inc({a},{k}); return v; }}"),a+k),
        4 => (format!("constexpr int bump(int& x) {{ return ++x; }}
constexpr int f(int x) {{ int n=bump(x); return x+n; }}
int main() {{ constexpr int v=f({a}); int y={k}; int z=bump(y); return v+z+y; }}"),2*(a+k+2)),
        5 => (format!("constexpr int pick(bool b) {{ if (b) throw 2; return {a}; }}
int main() {{
  constexpr int v=pick(false);
  try {{ return pick(true); }} catch (int e) {{ return v+e; }}
}}"),a+2),
        6 => (format!("int runtime(int x) {{ return 2*x; }}
constexpr int choose(int x) {{
  if (__builtin_is_constant_evaluated()) return x+{k};
  return runtime(x);
}}
int main() {{ constexpr int v=choose({a}); return v+choose({a}); }}"),3*a+k),
        7 => (format!("template<class T> constexpr int tag(T n) {{
  if (__builtin_is_constant_evaluated()) return n+1;
  return n+2;
}}
int main() {{ constexpr int x=tag({a}); int y=tag({k}u); return x+y; }}"), a+k+3),
        8 => (format!("constexpr int local(int n) {{ int* p=&n; *p+={k}; return n; }}
int main() {{ constexpr int x=local({a}); return x; }}"),a+k),
        9 => (format!("constexpr int select(bool b,int n) {{ return b ? n+1 : n-1; }}
int main() {{ constexpr int x=select({flag}, {a}+1); constexpr int y=select(!{flag},x+1); return y; }}"),a+2),
        10 => (format!("constexpr int score(const int& x) {{ return x+{k}; }}
int main() {{ constexpr int x={a}; constexpr int y=score(x); int v=x; ++v; return y+score(v); }}"),2*(a+k)+1),
        11 => (format!("int main() {{
  constexpr bool first=__builtin_is_constant_evaluated();
  bool second=__builtin_is_constant_evaluated();
  if (!first || second) return 255; return {a};
}}"),a),
        _ => unreachable!()
    }
}

// Ill-formed constant expressions, to be diagnosed during translation.
pub const REJECTED_CONSTANTS: [&str; 4] = [
    "constexpr int inc(int& x){return ++x;} int main(){int x=3; constexpr int v=inc(x); return v;}",
    "constexpr int choose(bool b){if(b)throw 2; return 5;} int main(){constexpr int v=choose(true);return v;}",
    "constexpr int f(int x){return 20/x;} int main(){constexpr int v=f(0);return v;}",
    "int runtime(int x){return x+1;} int main(){constexpr int v=runtime(4);return v;}",
];
