// Search by the sign of the sum of a full window. Return the earliest
// zero-based start, or -1 on a miss. A positive width is required.
// Evict the old reading before adding the next one. Only arithmetic
// through the first matching window must fit a signed int.
int window_first_ge(const int *p, int n, int width) {
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total >= 0) return i + 1 - width;
    }
    return -1;
}

int window_first_gt(int width, const int *p, int n) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total > 0) return i + 1 - width;
        ++i;
    }
    return -1;
}

int window_first_le(const int *p, int n, int width) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total <= 0) return i + 1 - width;
        ++i;
    }
    return -1;
}

int window_first_lt(int width, const int *p, int n) {
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total < 0) return i + 1 - width;
    }
    return -1;
}

int window_first_eq(const int *p, int n, int width) {
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total == 0) return i + 1 - width;
    }
    return -1;
}

int window_first_ne(int width, const int *p, int n) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (i < width) {
            total += p[i];
        } else {
            total -= p[i - width];
            total += p[i];
        }
        if (i + 1 >= width && total != 0) return i + 1 - width;
        ++i;
    }
    return -1;
}
