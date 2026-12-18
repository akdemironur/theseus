struct D;
struct B { int& log; ~B() { log = 40; } };
B* address(D* d);
struct A {
    D* owner;
    B* saved;
    int& out;
    ~A() { out += address(owner) == saved ? 2 : 1; }
};
struct D { A a; B b; };
B* address(D* d) { return &d->b; }
int main() {
    int n = 0;
    D* d = new D{{nullptr, nullptr, n}, {n}};
    d->a.owner = d;
    d->a.saved = &d->b;
    delete d;
    return n;
}
