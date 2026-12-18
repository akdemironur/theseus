pub const ARRAYS: u8 = 4;

// The positive cases never index a past-end element. Compare only addresses
// relative to the same array and bound every range-for by its static length.
pub fn array(kind: u8, initial: u8, k: u8, flag: bool) -> (String, u8) {
    let (body, result) = match kind {
        0 => {
            let index = k % 3;
            (
                format!(
                    "std::array<int,3> a={{{initial},{k}}}; int i={index};
  int& r=a[i]; ++r;
  if (&r!=&a[i]) return 255;
  return a[0]+a[1]+a[2];"
                ),
                initial + k + 1,
            )
        }
        1 => (
            format!(
                "std::array<int,3> a{{{{{initial},{k},2}}}}; int sum=0;
  for(int x:a) {{ ++x; sum+=x; }}
  return sum+a[0];"
            ),
            2 * initial + k + 5,
        ),
        2 => {
            let step = if flag { 2 } else { 3 };
            (
                format!(
                    "std::array<int,4> a{{{initial},{k},1,7}}; int i=0;
  for(int& x:a) {{ ++i; if(i==2) continue; if(i==4) break; x+={step}; }}
  int sum=0; for(const int& y:a) sum+=y;
  return sum;"
                ),
                initial + k + 8 + 2 * step,
            )
        }
        3 => {
            let last = k % 3;
            (
                format!(
                    "std::array<int,{}> a{{}}; int n={initial};
  for(int& x:a) {{ x=n; ++n; }}
  return a[0]+a[{last}];",
                    last + 1
                ),
                2 * initial + last,
            )
        }
        _ => unreachable!(),
    };
    (format!("#include <array>\nint main() {{ {body} }}"), result)
}

pub fn publication(payload: u8, store: &str, load: &str) -> String {
    format!(
        "#include <atomic>
#include <thread>
int main() {{
  int data=0;
  int result=0;
  std::atomic<int> flag{{0}};
  std::thread t1([&]{{ data={payload}; flag.store(1,std::memory_order_{store}); }});
  std::thread t2([&]{{ if(flag.load(std::memory_order_{load})) result=data; }});
  t1.join();
  t2.join();
  return result;
}}"
    )
}

pub fn bounds() -> Vec<(String, &'static str)> {
    ["int i=3;", "int i=-1;"].map(|decl| (
        format!("#include <array>\nint main() {{ std::array<int,3> a{{1,2,3}}; {decl} return a[i]; }}"),
        "std::array index out of bounds",
    )).into()
}

pub fn races() -> Vec<(String, &'static str)> {
    // Even one possible racing execution disqualifies a program from the
    // native campaign. The interpreter's fixed policy reads the published flag.
    [
        ("relaxed", "acquire"),
        ("release", "relaxed"),
        ("relaxed", "relaxed"),
    ]
    .map(|(store, load)| (publication(42, store, load), "data race"))
    .into()
}
