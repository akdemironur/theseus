struct B {
    int& out;
    B(B* p, int& n) : out(n) { out += p == this ? 40 : 1; }
    ~B() { out += 2; }
};
struct D : B {
    D(int& n) : B(this, n) { throw 0; }
    ~D() { out += 100; }
};
int main() {
    int n = 0;
    try { D d(n); } catch (int) { return n; }
    return 1;
}
