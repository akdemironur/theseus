// Return the zero-based start of a full window, or -1 if none exists.
// The first full window seeds the search even when every sum is negative.
int window_argmax_first(const int *p, int n, int width) {
    int total = 0;
    int best = 0;
    int start = -1;
    for (int i = 0; i < n; ++i) {
        if (i >= width) total -= p[i - width];
        total += p[i];
        if (i + 1 == width || (i + 1 > width && total > best)) {
            best = total;
            start = i + 1 - width;
        }
    }
    return start;
}

// An inclusive comparison moves the start to the last tied window.
int window_argmax_last(int width, const int *p, int n) {
    int total = 0;
    int best = 0;
    int start = -1;
    for (int i = 0; i < n; ++i) {
        if (i >= width) total -= p[i - width];
        total += p[i];
        if (i + 1 == width || (i + 1 > width && total >= best)) {
            best = total;
            start = i + 1 - width;
        }
    }
    return start;
}

int window_argmin_first(int width, const int *p, int n) {
    int i = 0;
    int total = 0;
    int best = 0;
    int start = -1;
    while (i < n) {
        if (i >= width) total -= p[i - width];
        total += p[i];
        if (i + 1 == width || (i + 1 > width && total < best)) {
            best = total;
            start = i + 1 - width;
        }
        ++i;
    }
    return start;
}

int window_argmin_last(const int *p, int n, int width) {
    int total = 0;
    int best = 0;
    int start = -1;
    for (int i = 0; i < n; ++i) {
        if (i >= width) total -= p[i - width];
        total += p[i];
        if (i + 1 == width || (i + 1 > width && total <= best)) {
            best = total;
            start = i + 1 - width;
        }
    }
    return start;
}
