// [expr.eq]/3.1 permits 0 or 1 for this comparison of unrelated arrays.
int main() {
    int a[1], b[1];
    return &a + 1 == &b;
}
