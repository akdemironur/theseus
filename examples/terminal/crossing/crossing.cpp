// Return the first index where the running total reaches the threshold.
// The suffix is never added once a match has been found.
int prefix_ge(const int *p, int n, int key) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += p[i];
        if (sum >= key) return i;
    }
    return -1;
}

int prefix_gt(int key, const int *p, int n) {
    int i = 0;
    int sum = 0;
    while (i < n) {
        sum += p[i];
        if (sum > key) return i;
        ++i;
    }
    return -1;
}

int prefix_le(int key, const int *p, int n) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += p[i];
        if (sum <= key) return i;
    }
    return -1;
}

int prefix_lt(const int *p, int n, int key) {
    int sum = 0;
    for (int i = 0; i < n; ++i) {
        sum += p[i];
        if (sum < key) return i;
    }
    return -1;
}

// Overshooting the target is not a hit. A later debit can bring the sum back.
int prefix_eq(int key, const int *p, int n) {
    int i = 0;
    int sum = 0;
    while (i < n) {
        sum += p[i];
        if (sum == key) return i;
        ++i;
    }
    return -1;
}

// Report the first departure, even if the final total equals the target.
int prefix_ne(int key, const int *p, int n) {
    int i = 0;
    int sum = 0;
    while (i < n) {
        sum += p[i];
        if (sum != key) return i;
        ++i;
    }
    return -1;
}
