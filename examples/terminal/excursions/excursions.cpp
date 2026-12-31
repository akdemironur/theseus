// The previous reading comes first. A new low cannot end a gain, so
// update it before attempting a subtraction that might underflow.
int max_rise(const int *p, int n, int key) {
    int low = key;
    int best = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] < low) low = p[i];
        else if (p[i] - low > best) best = p[i] - low;
    }
    return best;
}

// A new high cannot end a loss. Both queries allow choosing the same
// reading twice, so even an empty batch has a result of zero.
int max_drop(int key, const int *p, int n) {
    int i = 0;
    int high = key;
    int best = 0;
    while (i < n) {
        if (p[i] > high) high = p[i];
        else if (high - p[i] > best) best = high - p[i];
        ++i;
    }
    return best;
}
