struct X { ~X() noexcept(false) { throw 42; } };
int main() {
    try { X x; return 1; } catch (int n) { return n; }
}
