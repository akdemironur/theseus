void move_range(int* data, int src, int dst, int n) noexcept {
    int i = 0;
    if (dst < src) {
        while (i < n) {
            data[dst + i] = data[src + i];
            ++i;
        }
    } else {
        i = n;
        while (0 < i) {
            --i;
            data[dst + i] = data[src + i];
        }
    }
}
