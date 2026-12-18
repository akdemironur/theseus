int& g(int& i) { i *= 4; i += 1; return i; }
int f(int& i) { i *= 4; i += 2; return 1; }
int h(int& i) { i *= 4; i += 3; return 2; }
int main() {
    int i = 0;
    int n = f(g(i)) + h(i);
    return n == 3 ? i : 255;
}
