void reverse(int* a, int n) {
    int lo = 0;
    int hi = n;
    int tmp = 0;
    while (lo < hi) {
        --hi;
        tmp = a[lo];
        a[lo] = a[hi];
        a[hi] = tmp;
        ++lo;
    }
}
