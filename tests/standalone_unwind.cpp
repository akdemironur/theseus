struct X {
    int* p;
    X(int& n, bool fail) : p(&n) { if (fail) throw 1; }
    ~X() { ++*p; }
};

int main() {
    int n = 0;
    try {
        X a[2][2]{{{n, false}, {n, false}}, {{n, false}, {n, true}}};
    } catch (...) {
        return n;
    }
    return 99;
}
