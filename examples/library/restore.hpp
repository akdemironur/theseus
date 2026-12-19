inline int bump(int& x) { x = x + 1; return x; }

struct Restore {
    int& slot;
    int saved;

    Restore(int& x) : slot(x), saved(x) {}
    ~Restore() { slot = saved; }
};

inline int attempt(int& x, int a, int b) {
    Restore guard(x);
    int y = bump(x);
    if (a < b) throw y;
    return y;
}
