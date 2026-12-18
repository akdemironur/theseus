struct D {
    int* p;
    ~D() { *p = 42; }
};
struct R { const D& d; };
const D& bad() { throw 1; }

int main() {
    int n = 0;
    try {
        const R (&x)[2] = {{D{&n}}, {bad()}};
    } catch (int) {}
    return n;
}
