struct B {
    int& out;
    int n;
    int read() { return 42; }
    ~B() { out = 40; }
};

struct A {
    B* p;
    int& out;
    ~A() { int* q = &p->n; out = q ? 42 : 1; }
};
struct D { A a; B b; };
int main() {
    int n = 0;
    { D d{{nullptr, n}, {n, 7}}; d.a.p = &d.b; }
    return n;
}
