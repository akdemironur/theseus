struct D {
    int* p;
    ~D() { *p = 42; }
};
const D& pass(const D& x) { return x; }

int main() {
    int n = 0;
    bool b = false;
    const D& unused = b ? static_cast<const D&>(D{&n}) : pass(D{&n});
    return n;
}
