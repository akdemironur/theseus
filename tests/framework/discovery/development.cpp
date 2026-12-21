int close_gap(int* p, int n) {
    int lo = 0;
    int hi = n;
    while (lo != hi) {
        if (p[lo] < 0) ++lo;
        else --hi;
    }
    return hi - lo;
}

int classify(int* p, int n, int k) {
    int i = n;
    int below = 0;
    int rest = 0;
    while (i > 0) {
        --i;
        if (p[i] < k) ++below;
        else ++rest;
    }
    return below + rest;
}

void mark_backwards(int* p, int n) {
    int j = n;
    while (j != 0) {
        --j;
        p[j] = j;
    }
}

int countdown(int* p, int n) {
    int i = n;
    int j = 0;
    while (i > 0) {
        if (j > 0) --j;
        else {
            --i;
            j = n;
        }
    }
    return i;
}

int stride(int* p, int n) {
    int i = 0;
    while (i < n) i = i + 3;
    return i;
}

int weigh(int* p, int n) {
    int i = 0;
    int total = 0;
    while (i < n) {
        if (p[i] < 0) total = total + 2;
        else ++total;
        ++i;
    }
    return total;
}

int main() {
    int a[4]{-1, 0, 2, -3};
    int t = close_gap(a, 4) + classify(a, 4, 0);
    mark_backwards(a, 4);
    return t + countdown(a, 4) + stride(a, 4) + weigh(a, 4);
}
