struct E { int n; };
int f() { throw E{1}; }
int g() { throw E{2}; }
int main() {
    try { return f() + g(); }
    catch (E& e) { return e.n; }
}
