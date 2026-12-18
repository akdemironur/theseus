// Both elements of the omitted row have a default member initializer.
struct E { int n = 42; };
int main() {
    auto p = new E[1][2]{};
    int result = p[0][1].n;
    delete[] p;
    return result;
}
