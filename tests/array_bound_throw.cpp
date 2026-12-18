// The bound is not a constant expression. No initializer may run.
int fail() { throw 7; }
int main() {
    int n = 0;
    try {
        int* p = new int[n]{fail()};
        delete[] p;
    } catch (int i) {
        return i;
    } catch (...) {
        return 42;
    }
    return 1;
}
