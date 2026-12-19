struct Outer {
    int& cell;
    explicit Outer(int& value) : cell(value) {}
    ~Outer() { cell = 31; }
};

struct Inner {
    int& cell;
    explicit Inner(int& value) : cell(value) {}
    ~Inner() noexcept(false) { cell = 8; }
};

struct NestedPair {
    Outer low;
    Inner high;
    explicit NestedPair(int& value) : low(value), high(value) { throw 7; }
    ~NestedPair() noexcept(false) { low.cell = 0; }
};

int main() {
    int state = 5;
    try {
        NestedPair stack(state);
    } catch (int error) {
        return state - error;
    }
    return 1;
}
