int accepted(const int *p, int n, int limit) {
    int i = 0;
    int hits = 0;
    while (i < n) {
        if (p[i] >= 0)
            if (p[i] <= limit)
                ++hits;
        ++i;
    }
    return hits;
}
