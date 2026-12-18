struct Part {
    int value;
    int* log;
    Part() { value += 2; }
    ~Part() {
        if (log) *log = 10 * *log + value;
    }
};

struct Owner {
    Part parts[2];
};

int fail(int n) { throw n * 20; }

struct Failing {
    Owner inner;
    int code = fail(inner.parts[1].value);
};

int main() {
    int log = 0;
    try {
        Owner ready = Owner();
        ready.parts[0].log = &log;
        ready.parts[1].log = &log;
        ++ready.parts[1].value;
        // Failing's two completed parts have null log pointers.
        Failing* p = new Failing();
        delete p;
    } catch (int code) {
        if (log != 32) return 1;
        return code + 2;
    }
    return 2;
}
