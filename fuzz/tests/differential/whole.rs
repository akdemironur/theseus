// N4861 [expr.eq]/3, [basic.compound]/3-4 and [dcl.array]/6.
// A one-past address and the start of a different complete array admit
// either comparison result. Interior addresses of unrelated arrays cannot
// coincide. Avoid the open CWG 2786 cases at the outer boundary of a
// member array or at the end of a matrix's last row.
pub const SHAPES: u8 = 16;

pub fn whole(kind: u8, a: u8, k: u8, reverse: bool) -> (String, Vec<u8>) {
    let n = 1 + a % 4;
    let rows = 2 + k % 4;
    let unequal = (a ^ k) & 1 != 0;
    let op = if unequal { "!=" } else { "==" };
    let cmp = |x: &str, y: &str| {
        let (l, r) = if reverse { (y, x) } else { (x, y) };
        format!("{l} {op} {r}")
    };
    let arrays = format!("int a[{n}], b[{n}];");
    let matrix = format!("int a[{rows}][{n}];");
    let heap = format!("auto p = new int[{rows}][{n}]; int b[{n}];");
    let mut types = String::new();
    let mut cleanup = "";
    let (setup, comparison, equal) = match kind {
        // Only the pointer expression is evaluated. No uninitialized
        // element is read, and only the original new[] result is deleted.
        0 => (arrays, cmp("&a + 1", "&b"), None),
        1 => (
            format!("{arrays} int (&r)[{n}] = a; int (*p)[{n}] = &r;"),
            cmp("p + 1", "&b"),
            None,
        ),
        2 => (
            format!("{matrix} int b[{rows}][{n}];"),
            cmp("&a + 1", "&b"),
            None,
        ),
        3 => {
            types = "struct E { int x; };\n".into();
            (
                format!("E a[{n}]{{}}, b[{n}]{{}};"),
                cmp("&a + 1", "&b"),
                None,
            )
        }
        4 => {
            cleanup = "delete[] p;\n  ";
            (heap, cmp(&format!("p + {rows}"), "&b"), None)
        }
        5 => (format!("{matrix} int b[{n}];"), cmp("&b + 1", "a"), None),
        // Two ways of forming a whole-array address must use the same
        // identity. The start and end of one nonempty array are distinct.
        6 => (format!("int a[{n}];"), cmp("&a + 1", "&a"), Some(false)),
        7 => (
            format!("int a[{n}]; int (&r)[{n}] = a;"),
            cmp("&a + 1", "&r + 1"),
            Some(true),
        ),
        // Consecutive rows are contiguous. No arithmetic crosses a row.
        8 => (matrix, cmp("&a[0] + 1", "&a[1]"), Some(true)),
        9 => (matrix, cmp(&format!("a[0] + {n}"), "a[1]"), Some(true)),
        10 => (
            format!("{matrix} int b[{n}];"),
            cmp("&b + 1", "a + 1"),
            Some(false),
        ),
        11 => (
            format!("{matrix} int b[{rows}][{n}];"),
            cmp(&format!("a[0] + {n}"), "b[0]"),
            Some(false),
        ),
        12 => {
            cleanup = "delete[] p;\n  ";
            (heap, cmp("&b + 1", "p + 1"), Some(false))
        }
        13 => {
            types = format!("struct S {{ int before; int a[{n}]; int after; }};\n");
            ("S x, y;".into(), cmp("&x.a + 1", "&y.a"), Some(false))
        }
        // CWG 2302. A sibling comparison follows the target's record
        // layout. On x86-64 Linux consecutive int arrays need no padding.
        14 | 15 => {
            let gap = if kind == 14 { "" } else { "int gap; " };
            types = format!("struct S {{ int a[{n}]; {gap}int b[{n}]; }};\n");
            ("S x;".into(), cmp("&x.a + 1", "&x.b"), Some(kind == 14))
        }
        _ => unreachable!(),
    };
    let allowed = match equal {
        None => vec![0, 1],
        Some(same) => vec![u8::from(same ^ unequal)],
    };
    let source = format!(
        "{types}int main() {{\n  {setup}\n  int answer = {comparison};\n  {cleanup}return answer;\n}}"
    );
    (source, allowed)
}
