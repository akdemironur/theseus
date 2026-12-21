"""Static Python edges of the two public jobs that declare Python inputs."""
import ast
import sys

from bindings import ROOT, count, require

DEV = count.BASE + "development/"
CONT = "verification/continuation/"
DRIVER = DEV + "driver.py"
CATALOG = DEV + "catalog.py"
PINS = {
    DRIVER: "8dc70791db7a05a1962dcd92075308d13f9bb607f6e19f4a6cd8f29f133cc73b",
    CATALOG: "d5e1ac74f7c21c6c1f2b75adc783c6c8a8795c9594d8a3980feb0addd7e8e472",
    DEV + "matching.py": "5ad3fbe8b8fa9bb51d190317e1f16790ed298096ed0f688caa7b5620e6b7fa8d",
    DEV + "open_stack.py": "8b653d9a8c74c4332fe24eb8dfde6bc3a59c481e725b01a06aa0dfc8b887cf67",
    DEV + "replay.py": "2511e49cb14026ac3030164b48ed240bef901d43893a08effdff5aee0bae34e0",
    CONT + "checkpoints.py": "5637ae598c5d54b4fac5e2d735192cae484a81f4977b30f0a5087ca765111c2d",
    CONT + "predecessor.py": "6cf7f4bb616c4c14b182ea2701249b861312c6999a1b9bd59784bb5fcb126922",
    "scripts/framework_replay.py": "110c125d32e8b5ab5d04497f6e819c30fd9254cfba6945b8add9985efcae255d",
}


def imports(path, text):
    tree = ast.parse(text, filename=path)
    edges = []
    for node in ast.walk(tree):
        if not isinstance(node, (ast.ImportFrom, ast.Import)):
            continue
        require(not getattr(node, "level", 0), "relative import " + path)
        names = [node.module] if isinstance(node, ast.ImportFrom) else [t.name for t in node.names]
        for mod in names:
            if node not in tree.body:
                # Local to load(reader). Neither public job calls that function.
                require((path, node.lineno, mod) == (CONT + "predecessor.py", 131, "framework_accept"),
                        "unreviewed conditional import " + path)
                continue
            require(mod.isidentifier(), "qualified import " + mod)
            # driver inserts its own directory, then catalog prepends two paths.
            dirs = [DEV] if (path, mod) == (DRIVER, "catalog") else [CONT, "scripts/", DEV]
            options = [d + mod + s for d in dirs for s in (".py", "/__init__.py")
                       if (ROOT / (d + mod + s)).is_file()]
            if mod in sys.stdlib_module_names:
                require(not options, "local stdlib shadow " + mod)
                continue
            require(len(options) == 1 and options[0] in PINS, "unknown or ambiguous " + mod)
            edges.append(dict(line=node.lineno, name=mod, target=options[0]))
    return sorted(edges, key=lambda e: (e["line"], e["name"]))


def sources(rows, closure):
    cases = {"reverse": "views", "tree": "tree"}
    for row in rows:
        name = row["id"]
        declared = {p for p in count.selected(row)[2] if p.endswith(".py")}
        if name in cases:
            require(row["invocation"] == f'python3 -IB {DRIVER} run "$out/{name}" --case {cases[name]}'
                    and declared == {DRIVER, CATALOG}, "unexpected driver " + name)
        else:
            require(not declared, "unreviewed Python entry")
    graph, sites = {}, {}
    for path, pin in PINS.items():
        src = ROOT / path
        require(src.resolve() == src and count.digest(src.read_bytes()) == pin, "Python drift " + path)
        sites[path] = imports(path, src.read_text())
        graph[path] = {e["target"] for e in sites[path]}
    require(closure(graph, {DRIVER}) == set(PINS), "unreachable Python support")
    # The catalog includes all sibling Python files in its data checks.
    hashed = {DEV + p.name for p in (ROOT / DEV).glob("*.py")} - PINS.keys()
    return graph, sites, hashed
