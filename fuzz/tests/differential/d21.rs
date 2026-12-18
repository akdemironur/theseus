// Frozen source generator for replay of D21 only. The historical exit
// codes reproduce that report and cannot certify lifetime histories.
use super::local_arrays::{array, local_array};

// The three traces distinguish normal destruction, a failed explicit
// constructor, and a failed default constructor in a partly filled row.
// Eight base-five digits after a <= 63 leave signed int ample room.
pub fn original(kind: u8, a: u8, k: u8, heap: bool) -> (String, u8) {
    let (default, explicit, init, events): (&str, &str, &str, &[u32]) = match kind {
        9 => (
            "",
            "",
            "{{{n,1},{n,2}},{{n,3},{n,4}}}",
            &[1, 2, 3, 4, 4, 3, 2, 1],
        ),
        10 => (
            "",
            "if(id==4) throw code;",
            "{{{n,1},{n,2}},{{n,3},{n,4}}}",
            &[1, 2, 3, 4, 3, 2, 1],
        ),
        11 => (
            "throw code;",
            "",
            "{{{n,1},{n,2}},{{n,3}}}",
            &[1, 2, 3, 3, 2, 1],
        ),
        _ => return local_array(kind, a, k, heap),
    };
    let (create, release) = array(heap, "E", 2, "[2]", init);
    let run = if kind == 9 {
        format!("{{ {create} {release} }} return (n+{k})%251;")
    } else {
        format!("try {{ {create} {release} }} catch(int x) {{ return (n+x)%251; }} return 255;")
    };
    let result = events.iter().fold(u32::from(a), |n, d| 5 * n + d);
    (
        format!(
            "struct E {{
  int* log; int id; int code={k};
  E():log(nullptr),id(0) {{ {default} }}
  E(int& n,int i):log(&n),id(i) {{ n=5*n+id; {explicit} }}
  ~E() {{ if(log) *log=5*(*log)+id; }}
}};
int main() {{ int n={a}; {run} }}"
        ),
        ((result + u32::from(k)) % 251) as u8,
    )
}
