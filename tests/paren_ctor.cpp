struct Pair {
    int x, y;
    Pair(int a, int b) : x(a), y(b) {}
};
int main() {
    int n = 0;
    Pair p(n++, n++);
    return 10 * p.x + p.y;
}
