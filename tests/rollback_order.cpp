struct D {
    int* p;
    ~D() { *p = 10 * *p + 2; }
};
struct R {
    const D& d;
    int* q;
    ~R() { *q = 10 * *q + 4; }
};
const D& bad() { throw 1; }
int main() {
    int n = 0;
    try {
        R a[2]{{D{&n}, &n}, {bad(), &n}};
    } catch (int) {}
    return n;
}
