int bump(int& x) { x = x + 1; return x; }

struct Restore {
    int& slot;
    int saved;

    Restore(int& x) : slot(x), saved(x) {}
    ~Restore() { slot = saved; }
};

int attempt(int& x, int a, int b) {
    Restore guard(x);
    int y = bump(x);
    if (a < b) throw y;
    return y;
}

int main() {
    int x = 40;
    int i = 0;
    try {
        int y = attempt(x, i++, i++);
        return x + y + i;
    } catch (int e) {
        return x + e - i;
    }
}
