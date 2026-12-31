// The empty interval contributes zero. Each addition must fit in an int.
int subarray_max(const int *p, int n) {
    int best = 0;
    int current = 0;
    for (int i = 0; i < n; ++i) {
        if (current < 0) current = 0;
        current += p[i];
        if (current > best) best = current;
    }
    return best;
}

int subarray_min(int n, const int *p) {
    int i = 0;
    int best = 0;
    int current = 0;
    while (i < n) {
        if (current > 0) current = 0;
        current += p[i];
        if (current < best) best = current;
        ++i;
    }
    return best;
}

// Require n > 0 and a nonempty interval, even when all values have one sign.
int subarray_max_nonempty(int n, const int *p) {
    int i = 1;
    int best = p[0];
    int current = p[0];
    while (i < n) {
        if (current < 0) current = 0;
        current += p[i];
        if (current > best) best = current;
        ++i;
    }
    return best;
}

int subarray_min_nonempty(const int *p, int n) {
    int best = p[0];
    int current = p[0];
    for (int i = 1; i < n; ++i) {
        if (current > 0) current = 0;
        current += p[i];
        if (current < best) best = current;
    }
    return best;
}
