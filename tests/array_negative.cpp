// Lean only. Retain the signed bound before the conversion to size_t.
int main() {
    int n = -1;
    try {
        int* p = new int[n];
        delete[] p;
    } catch (int) {
        return 1;
    } catch (...) {
        return 42;
    }
    return 2;
}
