// Accumulate motion from the last reading, including the first step of this batch.
int total_variation(const int *p, int n, int key) {
    int previous = key;
    int total = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] > previous) total += p[i] - previous;
        else total += previous - p[i];
        previous = p[i];
    }
    return total;
}

// Measure every reading against one fixed setpoint.
int sum_abs_deviation(int key, const int *p, int n) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (p[i] > key) total += p[i] - key;
        else total += key - p[i];
        ++i;
    }
    return total;
}
