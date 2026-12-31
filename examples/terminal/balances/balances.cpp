// Include the opening balance. Each adjustment must fit when applied.
int balance_max(const int *p, int n, int key) {
    int total = key;
    int best = key;
    for (int i = 0; i < n; ++i) {
        total += p[i];
        if (total > best) best = total;
    }
    return best;
}

int balance_min(const int *p, int n, int key) {
    int i = 0;
    int total = key;
    int best = key;
    while (i < n) {
        total += p[i];
        if (best > total) best = total;
        ++i;
    }
    return best;
}
