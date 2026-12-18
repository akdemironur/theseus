// The argument's lifetime ends at the semicolon, after reference initialization.
// No subsequent expression reads the dangling reference.
const int& identity(const int& x) { return x; }
int main() { const int& r = identity(42); return 0; }
