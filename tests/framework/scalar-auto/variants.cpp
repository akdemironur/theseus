int below(int cutoff, const int* xs, int n) {
    int total = 0;
    int i = 0;
    while (i < n) {
        if (xs[i] < cutoff)
            ++total;
        ++i;
    }
    return total;
}

int after(int n, int pivot, const int* items) {
    int right = n;
    int mid = 0;
    int left = 0;
    while (left < right) {
        mid = left + (right - left) / 2;
        if (pivot < items[mid])
            right = mid;
        else
            left = mid + 1;
    }
    return left;
}

int length_only(const int* data, int n, int ignored) {
    int index = 0;
    while (index < n) {
        ++index;
    }
    return index;
}

int main() {
    int mixed[6]{7, 2, 7, 4, 9, 7};
    int sorted[6]{2, 4, 7, 7, 9, 13};
    int hits = below(7, mixed, 6);
    int pos = after(6, 7, sorted);
    int len = length_only(mixed, 6, 9);
    int no_hits = below(7, mixed, 0);
    int no_pos = after(0, 7, sorted);
    int no_len = length_only(sorted, 0, 9);
    return 100 * hits + 10 * pos + len + no_hits + no_pos + no_len;
}
