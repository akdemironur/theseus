// A reading outside [0, limit] interrupts the current run.
int longest_valid(const int *readings, int n, int limit) {
    int i = 0;
    int streak = 0;
    int best = 0;
    while (i < n) {
        if (readings[i] < 0) {
            streak = 0;
        } else if (readings[i] > limit) {
            streak = 0;
        } else {
            ++streak;
            if (streak > best) best = streak;
        }
        ++i;
    }
    return best;
}

int leading(const int *p, int n, int key) {
    int i = 0;
    while (i < n && (p[i] >= 0 && p[i] <= key)) ++i;
    return i;
}

int trailing(const int *p, int n, int key) {
    int len = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] >= 0 && p[i] <= key) ++len;
        else len = 0;
    }
    return len;
}

int total_valid(const int *p, int n, int key) {
    int count = 0;
    for (int i = 0; i < n; ++i)
        if (p[i] >= 0 && p[i] <= key) ++count;
    return count;
}
