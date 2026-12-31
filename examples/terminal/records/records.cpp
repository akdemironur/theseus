// The key is the record set before this batch. It contributes no count.
int record_high(const int *p, int n, int key) {
    int best = key;
    int count = 0;
    for (int i = 0; i < n; ++i) {
        if (p[i] > best) {
            best = p[i];
            ++count;
        }
    }
    return count;
}

int record_low(int key, const int *p, int n) {
    int i = 0;
    int count = 0;
    int best = key;
    while (i < n) {
        if (best > p[i]) {
            ++count;
            best = p[i];
        }
        ++i;
    }
    return count;
}

// These variants also count ties with the current record, including the key.
int record_high_or_tie(const int *p, int n, int key) {
    int i = 0;
    int best = key;
    int count = 0;
    while (i < n) {
        if (best <= p[i]) {
            best = p[i];
            ++count;
        }
        ++i;
    }
    return count;
}

int record_low_or_tie(int key, const int *p, int n) {
    int count = 0;
    int best = key;
    for (int i = 0; i < n; ++i) {
        if (p[i] <= best) {
            ++count;
            best = p[i];
        }
    }
    return count;
}
