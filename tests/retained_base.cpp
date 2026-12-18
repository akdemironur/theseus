struct D;
struct B { int& log; ~B() { log = 40; } };
B* convert(D* d);
struct A {
    D* owner;
    B* saved;
    int& out;
    ~A() { out += convert(owner) == saved ? 2 : 1; }
};
struct D : A, B {
    D(int& n) : A{this, nullptr, n}, B{n} { saved = this; }
};
B* convert(D* d) { return d; }
int main() {
    int n = 0;
    { D d(n); }
    return n;
}
