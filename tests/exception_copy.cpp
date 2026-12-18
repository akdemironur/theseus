// N4861 [except.throw]/5. Syntax only. See D35.
struct E { E() = default; E(const E&) = delete; };
int main() { throw E{}; }
