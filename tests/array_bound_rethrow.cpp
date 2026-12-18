// The unrelated local is destroyed before the outer handler resumes.
struct Guard {
    int& n;
    ~Guard() { n += 2; }
};
int fail() { throw 7; }
int main() {
    int n = 0;
    try {
        Guard g{n};
        try {
            int* p = new int[n](fail());
            delete[] p;
        } catch (int) {
            return 0;
        } catch (...) {
            n = 40;
            throw;
        }
    } catch (...) {
        return n;
    }
    return 1;
}
