// [stmt.jump]/2. The lifetime of x ends before the destructor runs.
struct S {
    int* p;
    ~S() { ++*p; }
};
int main() {
    S s{nullptr};
    int x = 0;
    s.p = &x;
}
