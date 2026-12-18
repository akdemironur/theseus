struct Pair { int x, y; };
int main() {
    int n = 0;
    Pair p(n++, n++);
    return 10 * p.x + p.y;
}
