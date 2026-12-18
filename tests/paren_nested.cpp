// The braced subobject owns the reference element. The enclosing
// parenthesized aggregate has only a by-value element.
struct D { int& n; ~D() { n = 0; } };
struct Inner { const D& d; };
struct Outer { Inner i; };
int main() {
    int n = 42;
    Outer o(Inner{D{n}});
    return n;
}
