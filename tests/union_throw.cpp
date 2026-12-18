union U { int x; int y; };
int fail() { throw 2; }

int main() {
    U u{40};
    try { u.y = fail(); }
    catch (int n) { return u.x + n; }
    return 0;
}
