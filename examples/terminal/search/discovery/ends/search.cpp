// Consume the left item on a match, otherwise consume the right item.
// Every iteration makes progress, including on a one-element window.
int count_from_ends(const int* data, int size, int key) {
    int lo = 0;
    int hi = size;
    int count = 0;
    while (lo < hi) {
        if (data[lo] == key) {
            ++count;
            ++lo;
        } else {
            hi = hi - 1;
            if (data[hi] == key)
                ++count;
        }
    }
    return count;
}
