// Only the first row completes. Each of its two elements appends one.
struct T {
    int* p;
    T(int* q, bool fail) : p(q) { if (fail) throw 1; }
    T() : p(nullptr) {}
    ~T() { if (p) ++*p; }
};
int main() {
    int n = 40;
    try {
        auto p = new T[2][2]({T(&n, false), T(&n, false)}, {T(&n, true)});
        delete[] p;
    } catch (int) {}
    return n;
}
