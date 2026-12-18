struct B {
    int* p;
    ~B() { *p = 10 * *p + 2; }
};
struct D : B {
    int* p;
    ~D() { *p = 10 * *p + 4; }
};

int main() {
    int n = 0;
    {
        const B& base = D{{&n}, &n};
        if (n != 0 || base.p != &n) return 1;
    }
    return n;
}
