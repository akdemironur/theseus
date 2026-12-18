struct D {
    int* p;
    ~D() { ++*p; }
};
using A = D[2];

int main() {
    int n = 0;
    const D& x = *(A{{&n}, {&n}} + 0);
    return n;
}
