struct C {
    int n;
    C(C* p, int v) : n(p == this ? v : 1) {}
};

struct Finish {
    C* target;
    ~Finish() { target->n += 2; }
};

int forty(const Finish&) { return 40; }

int main() {
    C c(&c, forty(Finish{&c}));
    return c.n;
}
