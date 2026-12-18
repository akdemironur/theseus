int& g(int& i) { i *= 3; i += 1; return i; }
int f(int n) { throw n; }
int h(int& i) { i *= 3; i += 2; return 0; }
int main() {
    int i = 0;
    try { return f(g(i)) + h(i); }
    catch (int n) { return 10*i + n; }
}
