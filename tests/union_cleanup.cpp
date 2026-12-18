union U { int x; int y; };
struct T {
    int n;
    ~T() noexcept(false) { throw 2; }
};
int main() {
    U u{1};
    try { u.y = T{40}.n; }
    catch (int n) { return u.y + n; }
    return 0;
}
