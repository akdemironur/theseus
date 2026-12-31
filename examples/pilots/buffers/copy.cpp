void copy(int* dst, const int* src, int n) {
    while (0 < n) {
        --n;
        dst[n] = src[n];
    }
}
