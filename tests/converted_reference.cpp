int*& g(int*& p) { ++p; return p; }
int f(int* const& p) { *p = 1; return 0; }
int h(int*& p) { *p = 2; ++p; return 0; }
int main() {
    int a[3] = {};
    int* p = &a[0];
    int n = f(g(p)) + h(p);
    return 9*a[0] + 3*a[1] + a[2] + n;
}
