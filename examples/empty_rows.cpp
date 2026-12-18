// A valid zero bound still yields an allocation for delete[].
// There is no first row, even when its element type has a constructor.
struct E {
    E() { throw 7; }
    ~E() {}
};
int main() {
    try {
        auto p = new E[0][2]{};
        delete[] p;
    } catch (int i) {
        return i;
    }
    return 42;
}
