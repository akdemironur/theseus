struct E {
    E*& saved;
    int& n;
    E(E*& p, int& x, bool fail) : saved(p), n(x) {
        if (fail) { saved = this; throw 1; }
    }
    ~E() { n = (&*saved == saved ? 42 : 1); }
};
struct Holder { E a[2]; };
int main() {
    E* p = nullptr;
    int n = 0;
    try { Holder h{{{p,n,false},{p,n,true}}}; }
    catch (int) { return n; }
    return 2;
}
