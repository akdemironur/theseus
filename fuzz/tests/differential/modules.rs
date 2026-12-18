use super::{invoke, native_exit, timed};
use std::path::Path;

// Module artifacts are compiler- and option-specific. Each variant gets its
// own temporary working directory, including GCC's implicit gcm.cache.
pub fn native(
    compiler: &str,
    clang: bool,
    opt: &str,
    interface: &Path,
    importer: &Path,
    reject: Option<&str>,
) -> Result<u8, String> {
    let dir = tempfile::tempdir().unwrap();
    let driver = || {
        let mut c = timed(compiler);
        c.current_dir(dir.path()).args(["-std=c++20", opt]);
        c
    };
    let mut compile = driver();
    if clang {
        compile
            .arg("--precompile")
            .arg(interface)
            .args(["-o", "counter.pcm"]);
    } else {
        compile
            .args(["-fmodules-ts", "-x", "c++", "-c"])
            .arg(interface)
            .args(["-o", "counter.o"]);
    }
    let built = invoke(&mut compile);
    if !built.status.success() {
        return Err(format!("interface {compile:?}: {built:?}"));
    }

    let mut consume = driver();
    if clang {
        consume.arg("-fmodule-file=counter=counter.pcm");
    } else {
        consume.arg("-fmodules-ts");
    }
    consume.arg(importer);
    if let Some(name) = reject {
        let failed = invoke(consume.arg("-fsyntax-only"));
        let stderr = String::from_utf8_lossy(&failed.stderr);
        if failed.status.code() != Some(1)
            || !stderr.contains("main.cpp:")
            || !stderr.contains(name)
        {
            return Err(format!("expected hidden {name} in {consume:?}: {failed:?}"));
        }
        return Ok(0);
    }
    let exe = dir.path().join("run");
    let built = invoke(
        consume
            .arg(if clang { "counter.pcm" } else { "counter.o" })
            .arg("-o")
            .arg(&exe),
    );
    if !built.status.success() {
        return Err(format!("importer {consume:?}: {built:?}"));
    }
    native_exit(exe)
}

pub const SHAPES: u8 = 4;

pub fn source(kind: u8, a: u8, k: u8, flag: bool) -> (String, String, u8) {
    let step = k + 1;
    let op = if flag {
        format!("b.x += {step};")
    } else {
        format!("b.x = b.x + {step};")
    };
    let (globals, imported, body, expected) = match kind {
        0 => (
            String::new(),
            "",
            format!("Box b{{{a}}}; int r=bump(b); return r+b.x;"),
            2 * (a + step),
        ),
        1 | 2 => {
            let init = if kind == 1 {
                format!("int seed() {{ return {a}; }}\nexport int state=seed();")
            } else {
                format!("export int state={a};")
            };
            (
                init,
                "int seen=++state;",
                "Box b{seen}; int r=bump(b); return state+r+b.x;".into(),
                3 * (a + 1) + 2 * step,
            )
        }
        3 => (
            String::new(),
            "",
            format!("Box b{{{a}}}; int first=bump(b); int last=bump(b); return first+last+b.x;"),
            3 * a + 5 * step,
        ),
        _ => unreachable!(),
    };
    let interface = format!(
        "export module counter;
export struct Box {{ int x; }};
{globals}
export int bump(Box& b) {{ {op} return b.x; }}
"
    );
    let importer = format!(
        "import counter;
{imported}
int main() {{ {body} }}
"
    );
    (interface, importer, expected)
}

pub const HIDDEN: &str = "export module counter;
struct Hidden { int n; };
int secret() { return 3; }
export int visible() { return secret(); }
";
pub const REJECTED: [(&str, &str); 2] = [
    ("import counter;\nint main() { return secret(); }", "secret"),
    (
        "import counter;\nint main() { Hidden x{2}; return x.n; }",
        "Hidden",
    ),
];
