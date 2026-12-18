struct D {
    int* p;
    int i;
    ~D() { *p = 0; }
};
using A = D[1];

int main() {
    int n = 42;
    const int& x = 0[A{{&n, 1}}].i;
    return n;
}
