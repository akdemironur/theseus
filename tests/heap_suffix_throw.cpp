struct E {
    int* log;
    int digit;
    E(int* p, int d) : log(p), digit(d) {}
    E() : log(nullptr), digit(0) { throw 1; }
    ~E() { *log = 10 * *log + digit; }
};
int main() {
    int log = 0;
    int n = 3;
    try {
        E* a = new E[n](E(&log, 2), E(&log, 4));
        delete[] a;
    } catch (int) {
        return log;
    }
    return 1;
}
