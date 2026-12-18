struct Guard {
    int& n;
    Guard(int& v) : n(v) {}
    ~Guard() { n += 2; }
};

struct C {
    Guard guard;
    C(C* p, int& n) : guard(n) { if (p == this) throw 40; }
    ~C() { guard.n += 100; }
};

int main() {
    int n = 0;
    try {
        C c(&c, n);
        return 1;
    } catch (int v) {
        return n + v;
    }
}
