void reverse(int* a, int n) {
    int lo = 0;
    int hi = n;
    int tmp = 0;
    while (lo < hi) {
        --hi;
        tmp = a[lo];
        a[lo] = a[hi];
        a[hi] = tmp;
        ++lo;
    }
}

int partition(int* a, int n, int key) {
    int left = 0;
    int i = 0;
    int tmp = 0;
    while (i < n) {
        if (a[i] < key) {
            tmp = a[left];
            a[left] = a[i];
            a[i] = tmp;
            ++left;
        }
        ++i;
    }
    return left;
}

int remove_if(int* a, int n, int key) {
    int i = 0;
    int w = 0;
    while (i < n) {
        if (a[i] != key) {
            a[w] = a[i];
            ++w;
        }
        ++i;
    }
    return w;
}

int fill_count(int* a, int n, int key) {
    int i = 0;
    int hits = 0;
    while (i < n) {
        a[i] = i;
        if (a[i] < key)
            ++hits;
        ++i;
    }
    return hits;
}

int main() {
    int values[5]{3, 1, 4, 1, 5};
    reverse(values, 5);
    int split = partition(values, 5, 3);
    int kept = remove_if(values, 5, 1);
    int hits = fill_count(values, 5, 2);
    return 100 * split + 10 * kept + hits + values[4];
}
