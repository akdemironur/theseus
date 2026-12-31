// Only full windows compete. The first one sets the result even when
// it is negative. A shorter input returns zero if every addition fits.
int window_max(const int *p, int n, int width) {
    int total = 0;
    int best = 0;
    for (int i = 0; i < n; ++i) {
        if (i < width) {
            total = total + p[i];
            if (i + 1 == width) best = total;
        } else {
            total = total - p[i - width] + p[i];
            if (total > best) best = total;
        }
    }
    return best;
}

// Require a positive width. Removing the outgoing value and adding
// the new value must each fit, including when they cancel out.
int window_min(int width, const int *p, int n) {
    int i = 0;
    int total = 0;
    int best = 0;
    while (i < n) {
        if (width <= i) {
            total -= p[i - width];
            total += p[i];
            if (total < best) best = total;
        } else {
            total += p[i];
            if (i == width - 1) best = total;
        }
        ++i;
    }
    return best;
}
