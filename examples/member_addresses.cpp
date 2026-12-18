struct Pair { int a, b; };
int main() {
    Pair p{40, 2};
    if (&p.a + 1 != &p.b) return 0;
    return p.a + p.b;
}
