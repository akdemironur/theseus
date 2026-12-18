struct D;
struct B;
B* convert(D* p);
struct B {
    int n;
    B(D* p) : n(convert(p) == this ? 42 : 1) {}
};
struct D : B {
    D() : B(this) {}
};
B* convert(D* p) { return p; }
int main() { D d; return d.n; }
