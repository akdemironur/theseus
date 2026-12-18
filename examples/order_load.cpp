int& g(int& x) { x = 1; return x; }
int h(int& x) { x = 2; return 0; }

int main() {
    int x = 0;
    return g(x) + h(x);
}
