int lower_bound(const int* data, int size, int key) {
    int lo = 0;
    int hi = size;
    int mid = 0;
    while (lo < hi) {
        mid = lo + (hi - lo) / 2;
        if (data[mid] < key)
            lo = mid + 1;
        else
            hi = mid;
    }
    return lo;
}

int count_equal(const int* data, int size, int key) {
    int i = 0;
    int count = 0;
    while (i < size) {
        if (data[i] == key)
            ++count;
        ++i;
    }
    return count;
}
