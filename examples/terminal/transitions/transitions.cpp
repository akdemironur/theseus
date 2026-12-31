// The key is the sample immediately before this batch.
int rises(const int *p, int n, int key) {
    int count = 0;
    int prev = key;
    for (int i = 0; i < n; ++i) {
        if (p[i] > prev) ++count;
        prev = p[i];
    }
    return count;
}

int repeats(const int *p, int n, int key) {
    int i = 0;
    int prev = key;
    int count = 0;
    while (i < n) {
        if (p[i] == prev) ++count;
        prev = p[i];
        ++i;
    }
    return count;
}
