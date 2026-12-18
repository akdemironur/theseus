struct C {
    int& n;
    C(C*, int& x) : n(x) { n += 10; }
    ~C() { n += 100; }
};

C* fail(C*) { throw 42; }

int main() {
    int n = 0;
    try {
        C c(fail(&c), n);
        return 1;
    } catch (int v) {
        return n + v;
    }
}
