// Zero is the end position when n is zero. Neither loop reads p then.
int argmin_first(const int *p, int n) {
    int best = 0;
    for (int i = 1; i < n; ++i) {
        if (p[i] < p[best]) best = i;
    }
    return best;
}

// The most recent peak wins a tie.
int argmax_last(int n, const int *p) {
    int i = 1;
    int best = 0;
    while (i < n) {
        if (p[i] >= p[best]) best = i;
        ++i;
    }
    return best;
}

int argmin_last(const int *p, int n) {
    int best = 0;
    for (int i = 1; i < n; ++i) {
        if (p[best] >= p[i]) best = i;
    }
    return best;
}

int argmax_first(int n, const int *p) {
    int best = 0;
    for (int i = 1; i < n; ++i) {
        if (p[best] < p[i]) best = i;
    }
    return best;
}
