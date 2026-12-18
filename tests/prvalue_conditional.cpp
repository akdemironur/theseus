struct D {
    int* p;
    ~D() { *p = 0; }
};
struct R { const D& d; };

int main() {
    int n = 42;
    R x = n ? R{D{&n}} : R{D{&n}};
    return n;
}
