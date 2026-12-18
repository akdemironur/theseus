struct C {
    C* p;
    int& sum;
    C(C* x, int& out) : p(x), sum(out) {}
    ~C() { sum += p == this ? 14 : 1; }
};

int main() {
    int sum = 0;
    for (int i = 0; i < 3; ++i) {
        C c(&c, sum);
        if (i == 0) continue;
        if (i == 2) break;
    }
    return sum;
}
