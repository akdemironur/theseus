struct E {
    E*& saved;
    int& n;
    E(E*& p, int& x, bool fail) : saved(p), n(x) {
        if (fail) { saved = this; throw 1; }
    }
    ~E() { n = (&*saved == saved ? 42 : 1); }
};
int main() {
    E* p = nullptr;
    int n = 0;
    try { E a[2]{{p,n,false},{p,n,true}}; }
    catch (int) { return n; }
    return 2;
}
