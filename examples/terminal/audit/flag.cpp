// Disposable mutation. The loop drops the input but leaves it sorted.
void dutch_flag(int* a, int n) noexcept {
    int lo = 0;
    int mid = 0;
    int hi = n;
    int tmp = 0;
    while (mid < hi) {
        a[mid] = 0;
        ++mid;
    }
}
