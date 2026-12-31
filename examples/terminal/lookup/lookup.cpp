// The log is in time order. Both endpoints of the valid range are included.
int first_valid(const int *p, int n, int key) {
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= key) return i;
    return -1;
}

int last_valid(const int *p, int n, int key) {
    int last = -1;
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= key) last = i;
    return last;
}
