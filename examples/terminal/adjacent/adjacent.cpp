// Length of the longest nondecreasing prefix.
int sorted_until(const int *p, int n) {
    for (int i = 1; i < n; ++i) {
        if (p[i - 1] > p[i]) return i;
    }
    return n;
}

// Length of the initial constant run.
int first_change(const int *p, int n) {
    for (int i = 1; i < n; ++i) {
        if (p[i - 1] != p[i]) return i;
    }
    return n;
}

// Left endpoint of the first equal pair, or n if there is none.
int adjacent_equal(int n, const int *p) {
    int i = 1;
    while (i < n) {
        if (p[i - 1] == p[i]) return i - 1;
        ++i;
    }
    return n;
}

int is_sorted(const int *p, int n) {
    for (int i = 1; i < n; ++i) {
        if (p[i] < p[i - 1]) return 0;
    }
    return 1;
}

int has_repeat(int n, const int *p) {
    int i = 1;
    while (i < n) {
        if (p[i - 1] == p[i]) return 1;
        ++i;
    }
    return 0;
}

// Count increases entirely within this batch.
int pair_rises(const int *p, int n) {
    int count = 0;
    for (int i = 1; i < n; ++i) {
        if (p[i] > p[i - 1]) ++count;
    }
    return count;
}

int pair_repeats(int n, const int *p) {
    int i = 1;
    int count = 0;
    while (i < n) {
        if (p[i - 1] == p[i]) ++count;
        ++i;
    }
    return count;
}
